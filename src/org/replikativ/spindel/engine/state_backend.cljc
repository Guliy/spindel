(ns org.replikativ.spindel.engine.state-backend
  "State backend abstraction for ExecutionContext.

  Provides pluggable storage strategies:
  - AtomBackend: Default async state (atom-based)
  - RefBackend: STM transactional state (ref-based, JVM only)
  - ImmutableBackend: Readonly snapshots (serializable)
  - OverlayBackend: Fork with delta storage (memory efficient)"
  (:require [incognito.edn :refer [read-string-safe]]))

;; =============================================================================
;; Protocol
;; =============================================================================

(defprotocol PStateBackend
  "Abstraction over state storage strategy."

  (backend-read [backend path]
    "Read value at path. Returns value or nil if not found.")

  (backend-write! [backend path f]
    "Apply function f to value at path, store result, return new value.

    For empty path, f is applied to entire state.
    For non-empty path, f is applied to value at path.")

  (backend-write-2! [backend path-a path-b f2]
    "Atomically transform the values at TWO paths in one commit.

    `f2` receives the current values `[a b]` and returns `[a' b']`;
    both are written in the same atomic state transition. This is the
    transactional-handoff primitive (issue #27 Phase C): popping a
    waiter from a primitive's state and appending its resume event to
    `[:engine/pending]` must be ONE transition, so a wakeup obligation
    is never in zero places (lost) or two places (double delivery).

    `f2` may be retried (CAS semantics) — it must be pure apart from
    idempotent volatile! captures. Returns nil.

    A single-function two-path op (not independent per-path fns)
    because the second write depends on the first's outcome: whether a
    waiter was popped decides whether an event is appended.")

  (backend-deref [backend]
    "Dereference entire state map (for inspection/serialization).")

  (backend-type [backend]
    "Return backend type keyword (:atom, :ref, :immutable, :overlay)."))

;; =============================================================================
;; AtomBackend - Default async state
;; =============================================================================

(defn- update-path
  "Keep absent nil writes absent; retain every core assoc on present paths
  so delta-tracking containers observe the same operations as update-in."
  [m path f]
  (if (= ::absent (get-in m path ::absent))
    (let [v (f nil)]
      (if (nil? v) m (assoc-in m path v)))
    (update-in m path f)))

(defrecord AtomBackend [state-atom]
  PStateBackend

  (backend-read [_ path]
    (get-in @state-atom path))

  (backend-write! [_ path f]
    (if (empty? path)
      ;; Swap entire state
      (swap! state-atom f)
      ;; Swap at path. An update fn that keeps an absent target absent
      ;; (`#(when % …)`) creates no entry: a nil node under `:nodes` has no
      ;; owner, and no sweep removes it.
      (get-in (swap! state-atom update-path path f) path)))

  (backend-write-2! [_ path-a path-b f2]
    (swap! state-atom
           (fn [m]
             (let [[a' b'] (f2 (get-in m path-a) (get-in m path-b))]
               (-> m
                   (assoc-in path-a a')
                   (assoc-in path-b b')))))
    nil)

  (backend-deref [_]
    @state-atom)

  (backend-type [_]
    :atom))

(defn create-atom-backend
  "Create AtomBackend with initial state."
  [initial-state]
  (->AtomBackend (atom initial-state)))

;; =============================================================================
;; OverlayBackend - Fork with delta storage
;; =============================================================================

(def non-inherited-paths
  "World-owned executable state: never read through, copied, or snapshotted."
  #{:world/ephemeral})

(def default-fork-local-paths
  "Default set of fork-local paths that don't fall back to parent.

  Fork-local state:
  - :track-subscriptions / :await-conts - Continuations specific to this fork
  - :subscriptions - Reverse index for those continuations; it must share their
    snapshot boundary or a fork can observe a parent registration without the
    matching continuation
  - :engine/* - Engine execution state (pending queue, draining flag, timers)

  Shared state (falls back to parent):
  - :nodes - Signal and spin nodes (shared observer graph for reactive invalidation)
  - :spin-tracking - Dependency tracking (transient accumulator)
  - :atoms - Runtime atoms

  :listeners is fork-local AND deliberately NOT copied into a fork by
  `fork-context` (unlike :await-conts) — so a fork starts with ZERO listeners.
  This is load-bearing: a listener is side-effecting egress (publish/notify), so a
  fork must not inherit-then-fire the parent's listener on a fork-private mutation
  (that would leak speculative state). A fork that wants to egress adds its own."
  (into non-inherited-paths
        #{:track-subscriptions :await-conts :subscriptions :engine/retired-conts
          :world/components :world/forkable-components
          :engine/pending :engine/draining?
          :engine/delayed-spins :engine/timer-handles :listeners
          :pending-callbacks :run-callbacks}))

(def ^:private deleted ::deleted)
(def ^:private full-replacement-key ::full-replacement)

(defn- full-replacement-map? [value]
  (and (map? value)
       (true? (get (meta value) full-replacement-key))))

(defn- mark-full-replacement [value]
  (if (map? value)
    (with-meta value (assoc (meta value) full-replacement-key true))
    value))

(defn- unmark-full-replacement [value]
  (if (full-replacement-map? value)
    (with-meta value (not-empty (dissoc (meta value) full-replacement-key)))
    value))

(defn full-replacement
  "Mark a map-valued initial overlay entry as authoritative.

  Ordinary map entries in an OverlayBackend's initial state are sparse entity
  deltas and inherit untouched entities from the parent. Use this marker when
  the supplied map is the complete value and parent entries must be hidden. The
  marker is internal metadata and is removed from every logical read."
  [value]
  (mark-full-replacement value))

(def ^:private tombstones-key ::tombstones)

(defn- flag-tombstone
  "`ov` flagged as holding tombstones when `value`, just written into it, is
  one. Reads of an overlay without the flag skip the tombstone checks, which
  otherwise walk every map they return: a particle reads its growing trace at
  every step, so the walk made a run quadratic in its length."
  [ov value]
  (if (identical? deleted value)
    (with-meta ov (assoc (meta ov) tombstones-key true))
    ov))

(defn- tombstones?
  "Whether a tombstone was ever written into the overlay map `ov`."
  [ov]
  (true? (get (meta ov) tombstones-key)))

(defn- holds-tombstone?
  "Whether the map `m` holds a tombstone at any depth (a supplied initial
  overlay, checked once). A full replacement is a complete logical value, not
  a sparse delta, so the walk does not descend into one: a fork's copied
  continuation tables are full replacements, and walking them made every fork
  cost the size of its parent's tables."
  [m]
  (boolean (some (fn [v] (or (identical? deleted v)
                             (and (map? v) (not (record? v))
                                  (not (full-replacement-map? v))
                                  (holds-tombstone? v))))
                 (vals m))))

(defn- deleted-ancestor?
  "True when an overlay path or one of its prefixes is an explicit tombstone."
  [overlay path]
  (boolean
   (some #(= deleted (get-in overlay (subvec (vec path) 0 %)))
         (range 1 (inc (count path))))))

(defn- revive-deleted-path
  "Replace tombstoned prefixes so a nested update can safely descend.

  Strict ancestors become maps; a tombstone at the target becomes nil so the
  caller's update function observes the same value as backend-read. A
  revived top-level map is a full replacement: the tombstone hid the
  parent's whole map, and a sparse map would let its entities show through
  again."
  [overlay path]
  (reduce (fn [state depth]
            (let [prefix (subvec (vec path) 0 depth)]
              (if (= deleted (get-in state prefix))
                (assoc-in state prefix (when (< depth (count path))
                                         (if (= 1 depth) (mark-full-replacement {}) {})))
                state)))
          overlay
          (range 1 (inc (count path)))))

(defn- materialize-entity-tombstones
  "Remove entity-level tombstones when a caller reads their containing map.

  Exact reads already treat a tombstoned path as absent through
  `deleted-ancestor?`. A top-level map read must present the same logical view;
  returning the sparse overlay marker as an ordinary value leaks implementation
  state into runtime queues such as `:engine/delayed-spins`."
  [value]
  (if (map? value)
    (reduce-kv (fn [logical k v]
                 (if (= deleted v)
                   (dissoc logical k)
                   logical))
               (unmark-full-replacement value)
               value)
    value))

(defn- materialize
  "`value` read from an overlay with or without tombstones (`tomb?`): the
  walk of `materialize-entity-tombstones` only when there can be any."
  [tomb? value]
  (if tomb? (materialize-entity-tombstones value) (unmark-full-replacement value)))

(defn- merge-entity-overlay
  "Apply a sparse entity map to its logical parent collection.

  OverlayBackend copies shared state at entity granularity. Consequently a
  read of the containing top-level collection must combine inherited entities
  with this layer's replacements and tombstones. Exact entity reads remain
  simple overrides and do not use this function."
  [parent-value overlay-value]
  (reduce-kv (fn [entities entity-id entity-value]
               (if (= deleted entity-value)
                 (dissoc entities entity-id)
                 (assoc entities entity-id entity-value)))
             (if (map? parent-value)
               parent-value
               (empty overlay-value))
             overlay-value))

(def ^:private not-held
  "The answer of a lookup in a map that does not hold the key. A private
  object: no value of the state is identical to it."
  #?(:clj (Object.) :cljs (js-obj)))

(defn- plain-hash-map?
  "Whether `m` is a hash map of the platform. The entries of such a map do
  not depend on the order of the writes that made it. An array map, a sorted
  map and a record do not give that guarantee."
  [m]
  #?(:clj (instance? clojure.lang.PersistentHashMap m)
     :cljs (instance? PersistentHashMap m)))

(defn- plain-map?
  "Whether `m` is an array map or a hash map of the platform: not a sorted
  map, not a record. Two keys of a plain map are one key only when they are
  equal."
  [m]
  (or (plain-hash-map? m)
      #?(:clj (instance? clojure.lang.PersistentArrayMap m)
         :cljs (instance? PersistentArrayMap m))))

(defn- independent-top-keys?
  "Whether the value of each top key of the view depends on that key only.
  This holds when the state of the parent and the overlay are plain maps. A
  sorted state with its own comparator can treat two top keys as one: a
  build then merges their values, and no cached value of one key is valid."
  [parent-state overlay]
  (and (or (nil? parent-state) (plain-map? parent-state))
       (plain-map? overlay)))

(defn- sparse-entities?
  "Whether the overlay value `v` is a sparse entity map: its entities
  override the entities of the parent, and the other entities show through."
  [v]
  (and (map? v) (not (record? v)) (not (full-replacement-map? v))))

(defn- base-value
  "The value that the parent gives to the view for `top-key`. A fork-local key
  takes nothing from the parent."
  [parent-state local-paths top-key]
  (when-not (contains? local-paths top-key)
    (get parent-state top-key)))

(defn- merge-top-key
  "Put the logical value of `top-key` into the view `state`. `base` is the
  value of the parent (`base-value`), `overlay-value` is the value that the
  overlay holds, `tomb?` is the tombstone flag of the overlay. The result
  depends on these three inputs only."
  [state tomb? top-key base overlay-value]
  (cond
    (= deleted overlay-value)
    (dissoc state top-key)

    (full-replacement-map? overlay-value)
    (assoc state top-key (materialize tomb? overlay-value))

    (record? overlay-value)
    (assoc state top-key overlay-value)

    (map? overlay-value)
    (assoc state top-key
           (reduce-kv (fn [entities entity-id entity-value]
                        (if (= deleted entity-value)
                          (dissoc entities entity-id)
                          (assoc entities entity-id entity-value)))
                      (if (map? base) base {})
                      overlay-value))

    :else
    (assoc state top-key overlay-value)))

(defn- merged-overlay-state
  "Materialize the shallow entity-level overlay view, applying tombstones.

  `cached` is an earlier view as `[parent-state overlay state]`, or nil. The
  function copies the value of a top key from that view when the parent
  value, the overlay value and the tombstone flag are the same objects as
  then, and the top keys are independent (`independent-top-keys?`). A fork
  that holds many tombstones under one key then walks them only when that
  key changes, not at each transaction."
  ([parent-state overlay local-paths]
   (merged-overlay-state parent-state overlay local-paths nil))
  ([parent-state overlay local-paths [cached-parent cached-overlay cached-state]]
   (let [tomb? (tombstones? overlay)
         reuse? (and (some? cached-overlay)
                     (= tomb? (tombstones? cached-overlay))
                     (independent-top-keys? parent-state overlay)
                     (independent-top-keys? cached-parent cached-overlay))]
     (reduce-kv
      (fn [state top-key overlay-value]
        ;; The value in the state that the build made so far. With
        ;; independent top keys it is the value of the parent (`base-value`).
        (let [base (get state top-key)]
          (if (and reuse?
                   ;; A keyword is the same key in every map. Another value
                   ;; can be equal to a key with another hash: an array map
                   ;; and a hash map then give different answers for it.
                   (keyword? top-key)
                   (identical? overlay-value (get cached-overlay top-key not-held))
                   (identical? base (base-value cached-parent local-paths top-key)))
            (if (contains? cached-state top-key)
              (assoc state top-key (get cached-state top-key))
              (dissoc state top-key))
            (merge-top-key state tomb? top-key base overlay-value))))
      ;; Fork-local top-level keys are authoritative in this layer. They were
      ;; copied explicitly at fork creation (or initialized empty) and must never
      ;; re-import values the parent registered afterward during a whole-state
      ;; transaction.
      (apply dissoc (or parent-state {}) local-paths)
      overlay))))

(defn- entity-changes!
  "Add to the transient `acc` the entity-level changes between two versions of
  the top-level map `top-key`.

  An update fn keeps the object of each entity it does not touch, so
  `identical?` settles most entries. Only a different object gets the full
  `=` comparison. A removed entity becomes a tombstone."
  [acc top-key old-value new-value]
  (let [acc (reduce-kv (fn [acc' entity-id new-entity]
                         (let [old-entity (get old-value entity-id)]
                           (if (or (identical? old-entity new-entity)
                                   (= old-entity new-entity))
                             acc'
                             (conj! acc' [[top-key entity-id] new-entity]))))
                       acc
                       new-value)]
    (reduce-kv (fn [acc' entity-id old-entity]
                 (if (or (contains? new-value entity-id) (nil? old-entity))
                   acc'
                   (conj! acc' [[top-key entity-id] deleted])))
               acc
               old-value)))

(defn- whole-state-changes
  "The overlay writes that turn the materialized state `merged` into
  `new-state`, as `[path value]` pairs.

  A whole-state transaction runs for every cached result and every recorded
  dependency. The earlier diff built key sets of every top-level map, also of
  maps the update fn did not touch. In a fork of a large parent that cost
  milliseconds per transaction. This diff skips an identical top-level value
  at once and walks the entries of a changed map without building sets.

  A changed map whose top key satisfies `replace?` is written whole, as a full
  replacement, instead of entity by entity: valid where no entity of it may
  fall through to the parent (see `replaced-top-key?`). Neither the write nor
  a later materialization then walks its entities, so a transaction costs the
  number of top-level keys, not the size of the world."
  [merged new-state replace?]
  (let [acc (reduce-kv
             (fn [acc top-key new-value]
               (let [old-value (get merged top-key)]
                 (cond
                   (identical? old-value new-value)
                   acc

                   (and (map? new-value) (not (record? new-value)) (replace? top-key))
                   (conj! acc [[top-key] (mark-full-replacement new-value)])

                   (and (map? old-value) (not (record? old-value))
                        (map? new-value) (not (record? new-value)))
                   (entity-changes! acc top-key old-value new-value)

                   (= old-value new-value)
                   acc

                   :else
                   (conj! acc [[top-key] (mark-full-replacement new-value)]))))
             (transient [])
             new-state)]
    (persistent!
     (reduce-kv (fn [acc top-key old-value]
                  (if (or (contains? new-state top-key) (nil? old-value))
                    acc
                    (conj! acc [[top-key] deleted])))
                acc
                merged))))

(defn fork-local-path?
  "Check if path is fork-local (should not fall back to parent).

  Uses the provided local-paths set or defaults to `default-fork-local-paths`."
  ([first-key]
   (fork-local-path? first-key default-fork-local-paths))
  ([first-key local-paths]
   (contains? local-paths first-key)))

(defn- replaced-top-key?
  "A predicate over top-level keys: whether a whole-state transaction may
  write that key's map whole into the overlay. True for a fork-local key,
  whose entities never fall through, and for every key over an immutable
  parent (a frozen fork's), which cannot change underneath: following it is
  the same as owning a copy. A fork following a live parent keeps the entity
  granularity for shared keys, so that it goes on seeing what the parent
  writes to entities it has not touched."
  [parent-backend local-paths]
  (if (or (nil? parent-backend) (= :immutable (backend-type parent-backend)))
    (constantly true)
    #(fork-local-path? % local-paths)))

(defn- owned-entities
  "The entity map of `top-key` in the overlay `ov`, for an entity write into
  it. Where the whole map may be owned (`replaced-top-key?`), the first such
  write takes the parent's map as its base and holds the result as a full
  replacement: over an immutable parent that is a shared reference, not a
  copy, and it spares every later materialization a rebuild per entity. A
  fork of a world that recorded n spins otherwise rebuilt its n-entity maps
  at each of its own n writes."
  [parent-backend local-paths ov top-key deleted-ancestor?]
  (let [entities (get ov top-key)]
    (cond
      ;; the overlay holds nil for the whole value: it hid the parent's map,
      ;; so the entities written into it must not show the parent's again
      (and (nil? entities) (contains? ov top-key))
      (mark-full-replacement {})

      (or (nil? parent-backend)
          (full-replacement-map? entities)
          deleted-ancestor?
          (not (or (nil? entities) (and (map? entities) (not (record? entities)))))
          (not ((replaced-top-key? parent-backend local-paths) top-key)))
      entities

      :else
      (let [inherited (when parent-backend (backend-read parent-backend [top-key]))]
        (cond
          (nil? inherited) (mark-full-replacement (or entities {}))
          (and (map? inherited) (not (record? inherited)))
          (mark-full-replacement (merge-entity-overlay inherited (or entities {})))
          :else entities)))))

(defn- cached-overlay-state [cache parent-state overlay local-paths]
  ;; Persistent roots are revision tokens. A following parent's materialized
  ;; root changes when any ancestor writes; a frozen parent's root is stable.
  ;; Concurrent computations may overwrite the cache in either order: every
  ;; use validates both inputs, including views computed in a retried CAS.
  (let [[cached-parent cached-overlay cached-state :as cached] @cache]
    (if (and (identical? parent-state cached-parent)
             (identical? overlay cached-overlay))
      cached-state
      ;; A miss rebuilds only the top keys that changed since the cached view.
      (let [state (merged-overlay-state parent-state overlay local-paths cached)]
        (reset! cache [parent-state overlay state])
        state))))

(def ^:private array-map-growth-limit
  "An array map that takes a new key when it holds this number of entries
  becomes a hash map."
  8)

(def ^:private small-build-limit
  "`built-entities` runs only when the parent map and the result hold this
  number of entries or fewer together."
  64)

#?(:clj
   (defn- hash-map-order
     "Compare the keys `a` and `b` by their place in the iteration of a hash
  map of the JVM. Returns 0 for two keys with the same 32-bit hash: the hash
  map keeps such keys in the order of their writes.

  A hash map is a trie over the hash, five bits at each level, from the low
  bits up. Each node iterates its slots in rising order. So the place of a
  key against another key depends on the two hashes only, not on the other
  keys of the map."
     [a b]
     (let [ha (bit-and (long (hash a)) 0xFFFFFFFF)
           hb (bit-and (long (hash b)) 0xFFFFFFFF)]
       (loop [shift 0]
         (if (> shift 30)
           0
           (let [c (compare (bit-and (unsigned-bit-shift-right ha shift) 31)
                            (bit-and (unsigned-bit-shift-right hb shift) 31))]
             (if (zero? c) (recur (+ shift 5)) c)))))))

#?(:clj
   (defn- built-entities
     "The entity map that a build gives for the parent value `base` and the
  sparse hash map `overlay-value`, when the result holds the keys
  `entity-keys`. The cost is the size of `base` and of the result, not the
  size of the overlay. Returns nil when the order of two keys is not known.

  A build applies every entity of the overlay to `base`, in the iteration
  order of the overlay. A tombstone of a key that `base` does not hold
  changes nothing. So the build is the same when it applies only the other
  entities: each key of `base` that the overlay holds, and each key of the
  result that `base` does not hold. `hash-map-order` gives their order."
     [base overlay-value entity-keys]
     (let [start (if (map? base) base {})
           effective (-> []
                         (into (filter #(contains? overlay-value %)) (keys start))
                         (into (remove #(contains? start %)) entity-keys))]
       ;; Keywords only: a keyword is equal to itself and to no other value,
       ;; so an array map and a hash map agree on which key they hold. Two
       ;; other values can be equal with different hashes; an array map
       ;; then finds the key that a hash map does not.
       (when (and (every? keyword? (keys start))
                  (every? keyword? entity-keys)
                  (every? #(contains? overlay-value %) effective))
         (let [ordered (sort hash-map-order effective)]
           (when (every? (fn [[a b]] (not (zero? (hash-map-order a b))))
                         (partition 2 1 ordered))
             (reduce (fn [entities k]
                       (let [v (get overlay-value k)]
                         (if (= deleted v)
                           (dissoc entities k)
                           (assoc entities k v))))
                     start
                     ordered)))))))

(defn- delta-entities
  "The entity map of a top key after the overlay stored `value` for
  `entity-id`, made without a walk of the overlay. `entities` is the value of
  the view before, `base` the value of the parent, `overlay-value` the
  overlay value after the write. Returns nil when the function cannot prove
  that a build of the key gives the same map, of the same kind and with the
  same order of entries. The caller then builds the key.

  A build starts from `base`, or from `overlay-value` when that is a full
  replacement, and applies the entities of the overlay.

  - When the build starts from a hash map, its result is a hash map with the
    same entries as `entities` after one `assoc` or `dissoc`.
  - When the build starts from an array map that can still grow into a hash
    map, and the result holds more entries than that limit, the build gives
    a hash map too.
  - Else `built-entities` runs the build on the entities that can change it.

  The entries of a hash map do not depend on the order of the writes. Two
  keys with the same 32-bit hash are the one exception: the hash map keeps
  them in the order of their writes. A build writes an entity at its place
  in the parent map or in the overlay. One `assoc` writes it last. The two
  differ only for an entity that was removed and comes back: `revived?`,
  the overlay held a tombstone for the id before this write. The first two
  rules do not apply to such a write.

  The entity id must be a keyword and the maps must be plain: then one key
  has one key object. ClojureScript makes a new object for each
  `(keyword s)`, so there the function always returns nil.

  Every key of the maps of the build must be a keyword. Two other values can
  be equal with different hashes, for example a Java list and a vector. An
  array map finds a key by equality. A hash map finds it by its hash, and
  compares by equality alone in a slot that holds one entry. So a map can
  hold such a pair as one key or as two keys, and that depends on the other
  keys and on the order of the writes. `sure` (see `sure-keys`) says what is
  known about the keys: `:sparse-keywords?` for a sparse overlay value, the
  delays `:base-keywords?` and `:replacement-keywords?` for the parent map
  and for a full replacement."
  [base overlay-value entities entity-id value revived? sure]
  #?(:cljs nil
     :clj
     (when (and (keyword? entity-id)
                (plain-map? entities)
                (plain-map? overlay-value))
       (let [result (if (= deleted value)
                      (dissoc entities entity-id)
                      (assoc entities entity-id value))
             base-size (if (map? base) (count base) 0)]
         (cond
           (full-replacement-map? overlay-value)
           (when (and (not revived?)
                      (plain-hash-map? overlay-value)
                      (plain-hash-map? result)
                      (force (:replacement-keywords? sure)))
             result)

           (and (map? base) (not (plain-map? base)))
           nil

           (not (:sparse-keywords? sure))
           nil

           (and (map? base) (not (force (:base-keywords? sure))))
           nil

           (and (not revived?) (plain-hash-map? base))
           (when (plain-hash-map? result) result)

           (and (not revived?)
                (<= base-size array-map-growth-limit)
                (plain-hash-map? result)
                (> (count result) array-map-growth-limit))
           result

           (and (plain-hash-map? overlay-value)
                (<= (+ base-size (count result)) small-build-limit))
           (built-entities base overlay-value (keys result))

           :else nil)))))

(defn- keyword-keys?
  "Whether every key of the map `m` is a keyword."
  [m]
  (reduce-kv (fn [_ k _] (if (keyword? k) true (reduced false))) true m))

#?(:clj
   (defn- checked-keyword-keys?
     "`keyword-keys?` of the map `m`, with a memory of the last answer for
  `top-key` in the atom `key-checks`. The answer for the map object that was
  checked last is also the answer for `m` when `m` is that object. It is
  the answer too when `m` came from that object by writes of keyword keys
  only: the caller then gives that object as `before`, else nil. A walk of
  a large parent map then runs once for each change of that map.

  The memory holds the map by a weak reference: it does not keep a map
  that the state no longer holds."
     [key-checks slot top-key before m]
     (let [[reference answer] (get-in @key-checks [slot top-key])
           checked (when reference (.get ^java.lang.ref.WeakReference reference))
           remember! (fn [answer]
                       (swap! key-checks assoc-in [slot top-key]
                              [(java.lang.ref.WeakReference. m) answer])
                       answer)]
       (cond
         (and (some? checked) (identical? checked m)) answer
         (and (some? checked) (some? before) (identical? checked before)) (remember! answer)
         :else (remember! (keyword-keys? m))))))

(defn- sure-keys
  "What `delta-entities` may assume about the keys under `top-key`.

  - `:sparse-keywords?`: every key of the sparse entity map of the overlay
    is a keyword. `weak-keys` names the top keys where a write put another
    key. A fork-local key is never sure: `compare-and-set-state!` writes it
    without a note.
  - `:base-keywords?`: a delay; every key of the parent map `base` is a
    keyword.
  - `:replacement-keywords?`: a delay; every key of the full replacement
    `overlay-after` is a keyword. `overlay-before` is the overlay value
    before the write. `keyword-writes?` says that this write put only
    keyword ids under `top-key`: only then the answer for `overlay-before`
    is the answer for `overlay-after`.

  ClojureScript carries no change (`delta-entities`), so it needs no answer."
  [{:keys [local-paths weak-keys key-checks]} top-key base
   overlay-before overlay-after keyword-writes?]
  #?(:cljs nil
     :clj
     {:sparse-keywords? (and (not (contains? local-paths top-key))
                             (not (contains? weak-keys top-key)))
      :base-keywords? (delay (checked-keyword-keys? key-checks :base top-key base base))
      :replacement-keywords? (delay (checked-keyword-keys?
                                     key-checks :replacement top-key
                                     (when keyword-writes? overlay-before)
                                     overlay-after))}))

(defn- revived?
  "Whether a write of `value` for `entity-id` brings back an entity that the
  overlay value `before` hides with a tombstone."
  [before entity-id value]
  (and (not (= deleted value))
       (map? before)
       (= deleted (get before entity-id))))

(defn- carried-values
  "The value of each top key of the view of `next-ov` over `parent-state`,
  made from `merged` and the `changes` of one whole-state transaction.
  `merged` is the view of the overlay before the transaction.

  The cost is the number of changes. A build walks every entity that the
  overlay holds, also every tombstone, and each transaction changes the
  overlay, so each transaction paid that walk.

  A change of one entity that `delta-entities` accepts is one `assoc` or
  `dissoc`. Every other changed key is built again from the parent and
  `next-ov`. The order of the top keys of the result has no meaning:
  `merged-overlay-state` takes only the values from it. Returns nil when the
  transaction changed the tombstone flag: the flag changes how a full
  replacement reads, also under a key that the transaction did not touch."
  [{:keys [local-paths] :as notes} parent-state merged ov next-ov changes]
  (when (and (= (tombstones? ov) (tombstones? next-ov))
             (independent-top-keys? parent-state ov)
             (independent-top-keys? parent-state next-ov))
    (let [tomb? (tombstones? next-ov)
          ;; The top keys under which this transaction wrote an entity id
          ;; that is not a keyword.
          other-ids (into #{}
                          (comp (map first)
                                (filter #(and (= 2 (count %)) (not (keyword? (second %)))))
                                (map first))
                          changes)]
      (first
       (reduce
        (fn [[view rebuilt] [path value]]
          (let [top-key (first path)
                base (base-value parent-state local-paths top-key)
                entities (when (and (= 2 (count path)) (not (contains? rebuilt top-key)))
                           (delta-entities base (get next-ov top-key) (get view top-key)
                                           (second path) value
                                           (revived? (get ov top-key) (second path) value)
                                           (sure-keys notes top-key base
                                                      (get ov top-key) (get next-ov top-key)
                                                      (not (contains? other-ids top-key)))))]
            (cond
              ;; `merged-overlay-state` builds a top key that is not a
              ;; keyword. No value is carried for it.
              (not (keyword? top-key)) [view rebuilt]
              (contains? rebuilt top-key) [view rebuilt]
              (some? entities) [(assoc view top-key entities) rebuilt]
              :else [(merge-top-key view tomb? top-key base (get next-ov top-key))
                     (conj rebuilt top-key)])))
        [merged #{}]
        changes)))))

(defn- carry-whole-state-view!
  "Store the view of `next-ov` in `cache` after a whole-state transaction.
  `merged-overlay-state` puts the carried values in the order of a build."
  [cache notes parent-state merged ov next-ov changes]
  (when (seq changes)
    (when-some [values (carried-values notes parent-state merged ov next-ov changes)]
      (reset! cache [parent-state next-ov
                     (merged-overlay-state parent-state next-ov (:local-paths notes)
                                           [parent-state next-ov values])]))))

(defn- carry-entity-writes!
  "Keep the cached view current after a path write changed the entities
  `touched` (pairs `[top-key entity-id]` of shared keys) and nothing else
  under their top keys. `ov` is the overlay before the write, `next-ov` the
  overlay after it.

  The cached view takes the write only when it holds the value of the top
  key from before the write, the overlay holds a sparse entity map before
  and after, the top keys are independent, and `delta-entities` accepts the
  change. In every other case the cache stays as it is, and the next read
  builds that top key again.

  The new cache entry names an overlay that never existed: the cached one
  with the new values of the touched keys. A reader compares each top key
  with it (`merged-overlay-state`), so the entry is valid for those keys."
  [cache {:keys [local-paths] :as notes} ov next-ov touched]
  (when (and (seq touched) (not (identical? ov next-ov)))
    (let [[cached-parent cached-overlay cached-state :as cached] @cache]
      (when (and (some? cached-overlay)
                 (= (tombstones? cached-overlay) (tombstones? ov) (tombstones? next-ov))
                 (independent-top-keys? cached-parent cached-overlay)
                 (plain-map? ov)
                 (plain-map? next-ov))
        (let [view (reduce
                    (fn [view [top-key entity-id]]
                      (let [before (get ov top-key not-held)
                            after (get next-ov top-key)
                            entity (get after entity-id not-held)
                            entities (when (and (keyword? top-key)
                                                (identical? before (get cached-overlay top-key not-held))
                                                (or (identical? before not-held) (sparse-entities? before))
                                                (sparse-entities? after)
                                                (not (identical? entity not-held)))
                                       (let [base (base-value cached-parent local-paths top-key)]
                                         (delta-entities base after (get view top-key) entity-id entity
                                                         (revived? before entity-id entity)
                                                         (sure-keys notes top-key base before after
                                                                    (every? #(keyword? (second %)) touched)))))]
                        (if (some? entities)
                          (assoc view top-key entities)
                          (reduced nil))))
                    cached-state
                    touched)]
          (when (some? view)
            (compare-and-set! cache cached
                              [cached-parent
                               (reduce (fn [overlay [top-key _]]
                                         (assoc overlay top-key (get next-ov top-key)))
                                       cached-overlay
                                       touched)
                               view])))))))

(defn- shared-entity-paths
  "The pairs `[top-key entity-id]` of the `paths` that write into an entity
  of a shared key. Empty when one of the `paths` writes the whole value of
  such a top key: that write changes more than the entity."
  [local-paths paths]
  (let [touched (into []
                      (comp (filter #(and (>= (count %) 2)
                                          (not (contains? local-paths (first %)))))
                            (map (fn [path] [(first path) (second path)])))
                      paths)
        whole-keys (into #{} (comp (filter #(< (count %) 2)) (map first)) paths)]
    (if (some #(contains? whole-keys (first %)) touched)
      []
      touched)))

(defn- cached-entities
  "The logical entity map of the shared key `top-key`, for a read of the
  whole map: the value of the cached view when the cache holds it for this
  parent value and this overlay value, else a merge of the two."
  [cache top-key parent-value overlay-value]
  (let [[cached-parent cached-overlay cached-state] @cache]
    (if (and (some? cached-overlay)
             (keyword? top-key)
             (independent-top-keys? cached-parent cached-overlay)
             (map? parent-value)
             (identical? parent-value (get cached-parent top-key))
             (identical? overlay-value (get cached-overlay top-key not-held))
             (contains? cached-state top-key))
      (get cached-state top-key)
      (merge-entity-overlay parent-value overlay-value))))

(defn- note-weak-keys!
  "Record in the atom `weak-keys` the top key of each of the `paths` that
  names an entity with an id that is not a keyword. The caller runs this
  before the overlay with that entity can be read, so `keyword-ids?` never
  answers true for a sparse entity map that holds such an id."
  [weak-keys paths]
  (doseq [path paths]
    (when (and (>= (count path) 2)
               (not (keyword? (second path)))
               (not (contains? @weak-keys (first path))))
      (swap! weak-keys conj (first path)))))

(defn- key-notes
  "What the backend knows about the keys of its maps, for `sure-keys`."
  [local-paths weak-keys key-checks]
  {:local-paths local-paths :weak-keys @weak-keys :key-checks key-checks})

;; `weak-keys` is an atom with the set of the top keys where the overlay can
;; hold a sparse entity map with a key that is not a keyword. `key-checks` is
;; an atom with the last answer of `checked-keyword-keys?` for each top key.
;; Both belong to the view cache: the stored overlay does not hold them.
(defrecord OverlayBackend [overlay-atom parent-backend local-paths view-cache weak-keys key-checks]
  PStateBackend

  (backend-read [this path]
    (if (empty? path)
      (backend-deref this)
      ;; Special handling for fork-local state (don't fall back to parent)
      (if (fork-local-path? (first path) local-paths)
        ;; Fork-local: overlay only, no parent fallback
        (let [overlay @overlay-atom
              tomb? (tombstones? overlay)]
          (when-not (and tomb? (deleted-ancestor? overlay path))
            (materialize tomb? (get-in overlay path))))
        ;; Shared state: check overlay, fall back to parent
        (let [overlay @overlay-atom
              tomb? (tombstones? overlay)
              overlay-val (get-in overlay path ::not-found)
              top-overlay (get overlay (first path) ::not-found)]
          (cond
            (and tomb? (deleted-ancestor? overlay path)) nil
            ;; this world wrote the whole value nil: nothing of the
            ;; parent's shows beneath it
            (and (> (count path) 1) (nil? top-overlay)) nil
            (and (> (count path) 1) (full-replacement-map? top-overlay))
            (materialize tomb?
                         (get-in (unmark-full-replacement top-overlay) (rest path)))
            (not= overlay-val ::not-found)
            (if (and (= 1 (count path))
                     (map? overlay-val)
                     (not (record? overlay-val))
                     (not (full-replacement-map? overlay-val)))
              ;; The whole entity map: from the cached view when it is
              ;; current, so the read does not walk every tombstone.
              (cached-entities
               view-cache (first path)
               (when parent-backend (backend-read parent-backend path))
               overlay-val)
              (materialize tomb? overlay-val))
            parent-backend (backend-read parent-backend path)
            :else nil)))))

  (backend-write! [this path f]
    ;; All writes go to overlay
    ;; CRITICAL: For shared state, use copy-on-write at entity level (e.g., full node)
    (if (empty? path)
      ;; Empty path = full state transaction
      ;; Apply `f` INSIDE the overlay CAS. The prior implementation computed
      ;; from @overlay-atom before swap!, so two whole-state transactions could
      ;; both claim the same continuation. Removed inherited entities are
      ;; written as nil tombstones; omission would fall through to the parent
      ;; backend and resurrect the removed subscription/continuation.
      (let [committed (volatile! nil)
            ;; What the attempt saw and made: the inputs of the carried view.
            attempt (volatile! nil)
            next-ov (swap! overlay-atom
                           (fn [ov]
                             (let [parent-state (when parent-backend
                                                  ;; Recursively materialized by the
                                                  ;; overlay backend implementation.
                                                  (backend-deref parent-backend))
                                   merged (cached-overlay-state view-cache parent-state ov local-paths)
                                   new-state (f merged)
                                   changes (whole-state-changes merged new-state
                                                                (replaced-top-key? parent-backend local-paths))
                                   next-ov (reduce (fn [next-ov [changed-path value]]
                                                     (flag-tombstone (assoc-in next-ov changed-path value) value))
                                                   ov
                                                   changes)]
                               ;; Reset on every retry; only the invocation whose CAS commits
                               ;; determines the auxiliary return value.
                               (vreset! committed new-state)
                               (vreset! attempt [parent-state merged ov next-ov changes])
                               (note-weak-keys! weak-keys (map first changes))
                               next-ov)))
            [parent-state merged ov attempt-ov changes] @attempt]
        ;; The next transaction reads its view from the cache. Without this
        ;; step it builds the view again, because the overlay just changed.
        (when (identical? next-ov attempt-ov)
          (carry-whole-state-view! view-cache (key-notes local-paths weak-keys key-checks)
                                   parent-state merged ov next-ov changes))
        @committed)

      ;; Non-empty path
      ;; CRITICAL: All writes must be atomic (f runs inside swap!) to prevent
      ;; concurrent read-modify-write races on the overlay atom.
      ;; The previous read-outside/write-inside pattern lost events when
      ;; concurrent threads (drain + enqueue) modified the same fork-local path.
      (let [is-shared? (not (fork-local-path? (first path) local-paths))
            path-depth (count path)]

        (cond
          (and is-shared? (>= path-depth 2))
          ;; Shared path with depth ≥ 2: Copy-on-write at entity level
          ;; e.g., [:nodes spin-1 :dirty?] → copy entire [:nodes spin-1] node
          (let [top-key (first path)
                entity-id (second path)
                entity-path [top-key entity-id]
                field-path (vec (drop 2 path))]
            (let [before (volatile! nil)
                  _ (note-weak-keys! weak-keys [path])
                  next-ov
                  (swap! overlay-atom
                         (fn [ov0]
                              ;; Reset on every retry: the overlay that the
                              ;; committed attempt started from.
                           (vreset! before ov0)
                           (let [tomb? (tombstones? ov0)
                                 tombstoned? (and tomb? (= deleted (get-in ov0 path)))
                                 has-deleted-ancestor? (and tomb? (deleted-ancestor? ov0 path))
                                 ov (if has-deleted-ancestor?
                                      (revive-deleted-path ov0 path)
                                      ov0)
                                 entities (owned-entities parent-backend local-paths ov top-key
                                                          has-deleted-ancestor?)
                                 local-entity (get entities entity-id ::not-found)
                                 entity (if (and (= local-entity ::not-found)
                                                 parent-backend
                                                 (not has-deleted-ancestor?)
                                                 (not (full-replacement-map? entities)))
                                          (or (backend-read parent-backend entity-path)
                                              ::not-found)
                                          local-entity)
                                 current (if (= entity ::not-found)
                                           ::not-found
                                           (get-in entity field-path ::not-found))
                                 new-val (f (when-not (= current ::not-found) current))]
                             (cond
                                  ;; Retain a tombstone when f leaves it absent.
                               (and tombstoned? (nil? new-val))
                               (flag-tombstone (assoc-in ov path deleted) deleted)

                                  ;; Do not copy an inherited entity for a no-op
                                  ;; on one of its absent fields.
                               (and (= current ::not-found) (nil? new-val))
                               ov0

                               :else
                                  ;; Update the entity before installing it: one
                                  ;; rebuild of the overlay, including first CoW.
                               (assoc ov top-key
                                      (assoc entities entity-id
                                             (if (empty? field-path)
                                               new-val
                                               (assoc-in (when-not (= entity ::not-found) entity)
                                                         field-path new-val))))))))
                  v (get-in next-ov path)]
              ;; The write changed one entity: the cached view takes it.
              (carry-entity-writes! view-cache (key-notes local-paths weak-keys key-checks)
                                    @before next-ov [entity-path])
              (when-not (= deleted v) v)))

          (and is-shared? parent-backend)
          ;; Shared depth-1 path: seed the overlay with parent's current
          ;; value on first write, then apply f. Without this seeding,
          ;; (swap! overlay-atom update-in path f) would call f with nil
          ;; (overlay is empty at this path), and whatever f returns
          ;; would shadow parent for all future reads via this fork.
          ;; That's the depth-1 analogue of the depth-≥2 CoW above —
          ;; fork's first write would silently discard parent's value
          ;; instead of extending it.
          ;;
          ;; Concretely, this matters for accumulator-style depth-1
          ;; paths like :engine/cancelled-tokens (a set of UUIDs
          ;; describing which external-await gates have been tripped).
          ;; Parent may have tripped {A}; without seeding, fork's first
          ;; trip would land #{B} in fork's overlay and the orphaned
          ;; closure for A would fire in fork's drain.
          ;;
          ;; Once seeded, fork's overlay has its own copy and parent's
          ;; later additions are NOT visible to fork — fork has CoW'd
          ;; the path. This matches the depth-≥2 CoW divergence
          ;; semantic and is the property tests like
          ;; `fork-isolated-cancellation` rely on.
          (unmark-full-replacement
           (get
            (swap! overlay-atom
                   (fn [ov]
                     (let [overlay-val (get ov (first path) ::not-found)
                           parent-val (when (or (= overlay-val ::not-found)
                                                (and (map? overlay-val)
                                                     (not (record? overlay-val))
                                                     (not (full-replacement-map? overlay-val))))
                                        (backend-read parent-backend path))
                           current (cond
                                     (= overlay-val ::not-found) parent-val
                                     (= overlay-val deleted) nil
                                     (full-replacement-map? overlay-val)
                                     (unmark-full-replacement overlay-val)
                                     (and (map? overlay-val) (not (record? overlay-val)))
                                     (merge-entity-overlay parent-val overlay-val)
                                     :else overlay-val)]
                       (assoc ov (first path) (mark-full-replacement (f current))))))
            (first path)))

          :else
          ;; Fork-local path (no parent fallback by design) or root
          ;; backend (no parent): direct write. A whole map written here is
          ;; authoritative, so it is held as a full replacement; `f` and the
          ;; caller see it without the marker.
          (unmark-full-replacement
           (get-in
            (swap! overlay-atom
                   (fn [ov]
                     (let [ov (if (tombstones? ov)
                                (revive-deleted-path ov path)
                                ov)]
                       (if (= 1 (count path))
                         (assoc ov (first path)
                                (mark-full-replacement
                                 (f (unmark-full-replacement (get ov (first path))))))
                         (let [ov (update-in ov path f)
                               top (get ov (first path))]
                           (if (and (map? top) (not (record? top))
                                    (not (full-replacement-map? top)))
                             (assoc ov (first path) (mark-full-replacement top))
                             ov))))))
            path))))))

  (backend-write-2! [_ path-a path-b f2]
    ;; Both paths committed in ONE swap on the overlay atom — atomic
    ;; within this fork. Shared paths are CoW-seeded from the parent
    ;; exactly like backend-write!'s single-path branches (entity level
    ;; for depth ≥ 2, whole value for depth 1); fork-local paths write
    ;; directly. After seeding, the fork has diverged from the parent's
    ;; copy — the standard overlay CoW semantic.
    (letfn [(seed [ov path]
              (cond
                (deleted-ancestor? ov path)
                (revive-deleted-path ov path)

                (or (fork-local-path? (first path) local-paths)
                    (nil? parent-backend))
                ov

                ;; nil held for the whole value hid the parent's map
                (and (>= (count path) 2)
                     (contains? ov (first path))
                     (nil? (get ov (first path))))
                (assoc ov (first path) (mark-full-replacement {}))

                :else
                (let [depth (count path)
                      seed-path (if (>= depth 2)
                                  (vec (take 2 path)) ;; entity-level CoW
                                  path)
                      full-top? (full-replacement-map?
                                 (get ov (first path)))]
                  (if (not= ::not-found (get-in ov seed-path ::not-found))
                    (if (and (= depth 1)
                             (map? (get-in ov seed-path))
                             (not (record? (get-in ov seed-path)))
                             (not (full-replacement-map? (get-in ov seed-path))))
                      (assoc-in ov seed-path
                                (mark-full-replacement
                                 (merge-entity-overlay
                                  (backend-read parent-backend seed-path)
                                  (get-in ov seed-path))))
                      ov)
                    (if-some [parent-val (when-not full-top?
                                           (backend-read parent-backend seed-path))]
                      (assoc-in ov seed-path
                                (if (= depth 1)
                                  (mark-full-replacement parent-val)
                                  parent-val))
                      ov)))))]
      (let [start (volatile! nil)
            _ (note-weak-keys! weak-keys [path-a path-b])
            next-ov
            (swap! overlay-atom
                   (fn [ov0]
                     ;; Reset on every retry: the overlay that the committed
                     ;; attempt started from.
                     (vreset! start ov0)
                     (let [tombstoned-a? (= deleted (get-in ov0 path-a))
                           tombstoned-b? (= deleted (get-in ov0 path-b))
                           ov (-> ov0 (seed path-a) (seed path-b))
                           read-local (fn [path]
                                        (when-not (and (tombstones? ov) (deleted-ancestor? ov path))
                                          (unmark-full-replacement (get-in ov path))))
                           [a' b'] (f2 (read-local path-a) (read-local path-b))
                           ;; f2 keeps a tombstoned target absent: keep the tombstone.
                           va (cond
                                (and tombstoned-a? (nil? a')) deleted
                                ;; a whole map, shared or fork-local, is held as
                                ;; a full replacement (read back unmarked above)
                                (= 1 (count path-a))
                                (mark-full-replacement a')
                                :else a')
                           vb (cond
                                (and tombstoned-b? (nil? b')) deleted
                                ;; a whole map, shared or fork-local, is held as
                                ;; a full replacement (read back unmarked above)
                                (= 1 (count path-b))
                                (mark-full-replacement b')
                                :else b')]
                       (-> ov
                           (assoc-in path-a va)
                           (assoc-in path-b vb)
                           (flag-tombstone va)
                           (flag-tombstone vb)))))]
        ;; The cached view takes the entities that the two paths changed.
        (carry-entity-writes! view-cache (key-notes local-paths weak-keys key-checks)
                              @start next-ov
                              (shared-entity-paths local-paths [path-a path-b]))))
    nil)

  (backend-deref [_]
    ;; The protocol promises the entire state for inspection and snapshots.
    ;; Materialize recursively so nested overlays include inherited entities
    ;; and every ancestor's tombstones. Diagnostics that need only this sparse
    ;; layer can inspect :overlay-atom directly.
    (cached-overlay-state
     view-cache
     (when parent-backend (backend-deref parent-backend))
     @overlay-atom
     local-paths))

  (backend-type [_]
    :overlay))

(defn entity-locality
  "A predicate `(local? top-key entity-id)`: whether a write to that entity
  in `backend` changes only state this world already owns. True for every
  entity of a non-overlay backend. For an OverlayBackend: true for a
  fork-local top key (its entities never fall through), or when the
  overlay already holds its own copy (or tombstone) of the entity; false
  when the entity is read through from the parent — a write would copy it
  into the overlay and the fork would stop following the parent there.

  Over an immutable parent the overlay may hold a whole map it took from
  the parent (`owned-entities`); an entry of it that is still the parent's
  object is inherited, not this world's own, as it was before the map was
  taken.

  Read once from the overlay as it is now; a copy only ever becomes local,
  so a predicate taken before a transaction errs on the side of `false`."
  [backend]
  (if (instance? OverlayBackend backend)
    (let [ov @(:overlay-atom backend)
          local-paths (:local-paths backend)
          parent (:parent-backend backend)
          frozen-parent? (some-> parent backend-type (= :immutable))]
      (fn [top-key entity-id]
        (or (fork-local-path? top-key local-paths)
            (let [entities (get ov top-key)]
              (cond
                (identical? deleted entities) true
                (not (and (map? entities) (not (record? entities)))) false
                (not (contains? entities entity-id)) false
                (and frozen-parent? (full-replacement-map? entities))
                (not (identical? (get entities entity-id)
                                 (backend-read parent [top-key entity-id])))
                :else true)))))
    (constantly true)))

(defn unchanged-write?
  "A predicate `(unchanged? top-key entity-id current new)`: whether writing
  `new` over `current` at that entity of `backend` would change nothing a
  reader can tell, so the write may be skipped. `new` must be `identical?`
  to `current`, and the entity must not be one the write would copy out of
  a parent that can still change: it is this world's own (`entity-locality`),
  or the parent is immutable (a frozen fork's), so following it is the same
  as owning a copy."
  [backend]
  (let [local? (entity-locality backend)
        frozen-parent? (and (instance? OverlayBackend backend)
                            (some-> (:parent-backend backend) backend-type (= :immutable)))]
    (fn [top-key entity-id current new]
      (and (identical? current new)
           (or frozen-parent? (local? top-key entity-id))))))

(defn create-overlay-backend
  "Create OverlayBackend with empty overlay over parent backend.

  Args:
    parent-backend - The parent backend to delegate reads to for shared state
    initial-overlay - Initial overlay state map (default: {})
    local-paths - Set of path keys that are fork-local and don't fall back to parent
                  (default: default-fork-local-paths)"
  ([parent-backend]
   (create-overlay-backend parent-backend {} default-fork-local-paths))
  ([parent-backend initial-overlay]
   (create-overlay-backend parent-backend initial-overlay default-fork-local-paths))
  ([parent-backend initial-overlay local-paths]
   ;; A fork-local map is authoritative in this layer: held as a full
   ;; replacement, materializing it is O(1) instead of a rebuild per entity.
   ;; It is a logical value (`fork-context` copies it through reads, which
   ;; never return tombstones), so it is not walked for any.
   (let [initial-overlay (reduce-kv (fn [ov k v]
                                      (if (and (fork-local-path? k local-paths)
                                               (map? v) (not (record? v)))
                                        (assoc ov k (mark-full-replacement v))
                                        ov))
                                    initial-overlay
                                    initial-overlay)]
     (->OverlayBackend (atom (if (holds-tombstone? initial-overlay)
                               (with-meta initial-overlay (assoc (meta initial-overlay) tombstones-key true))
                               initial-overlay))
                       parent-backend local-paths (atom nil)
                       ;; A sparse entity map of the initial overlay can
                       ;; hold any key.
                       (atom (into #{}
                                   (keep (fn [[k v]]
                                           (when (and (sparse-entities? v)
                                                      (not-every? keyword? (keys v)))
                                             k)))
                                   initial-overlay))
                       (atom {})))))

;; =============================================================================
;; Safe Printing (prevent circular reference overflow)
;; =============================================================================

;; Backend state-atom can contain the entire runtime state which may have
;; circular references back to the ExecutionContext. Override print methods
;; to show summaries instead of full state.

#?(:clj
   (do
     (defmethod print-method AtomBackend [b ^java.io.Writer w]
       (.write w (str "#AtomBackend{:keys " (keys @(:state-atom b)) "}")))
     (defmethod print-method OverlayBackend [b ^java.io.Writer w]
       (.write w (str "#OverlayBackend{:overlay-keys " (keys @(:overlay-atom b)) "}"))))
   :cljs
   (do
     (extend-type AtomBackend
       IPrintWithWriter
       (-pr-writer [b writer _opts]
         (-write writer (str "#AtomBackend{:keys " (keys @(.-state-atom b)) "}"))))
     (extend-type OverlayBackend
       IPrintWithWriter
       (-pr-writer [b writer _opts]
         (-write writer (str "#OverlayBackend{:overlay-keys " (keys @(.-overlay-atom b)) "}"))))))

;; =============================================================================
;; Fork Type Helpers
;; =============================================================================

(def fork-type-local-paths
  "Predefined local-paths sets for common fork types.

  :thread - Chat threads with isolated conversation but shared DB
  :exploration - AI explorations with isolated conversation and speculative DB
  :branch - Durable branches with isolated conversation"
  {:thread      (conj default-fork-local-paths :conversation)
   :exploration (into default-fork-local-paths #{:conversation :db :base-db})
   :branch      (conj default-fork-local-paths :conversation)})

(defn local-paths-for-fork-type
  "Get local-paths set for a fork type keyword.

  Supports:
  - :thread - Isolated conversation, shared live DB connection
  - :exploration - Isolated conversation + speculative DB snapshot
  - :branch - Isolated conversation (DB handled by versioning API)

  Returns default-fork-local-paths for unknown types."
  [fork-type-key]
  (get fork-type-local-paths fork-type-key default-fork-local-paths))

;; =============================================================================
;; ImmutableBackend - Readonly snapshots
;; =============================================================================

(defrecord ImmutableBackend [state-map metadata]
  PStateBackend

  (backend-read [_ path]
    (get-in state-map path))

  (backend-write! [_ path _f]
    (throw (ex-info "Cannot write to immutable backend - use thaw-snapshot first"
                    {:backend-type :immutable
                     :path path})))

  (backend-write-2! [_ path-a path-b _f2]
    (throw (ex-info "Cannot write to immutable backend - use thaw-snapshot first"
                    {:backend-type :immutable
                     :path [path-a path-b]})))

  (backend-deref [_]
    state-map)

  (backend-type [_]
    :immutable))

(defn create-immutable-backend
  "Create ImmutableBackend from state map."
  ([state-map]
   (create-immutable-backend state-map {}))
  ([state-map metadata]
   (->ImmutableBackend state-map metadata)))

(defn thaw-backend
  "Convert immutable backend to writable atom backend."
  [backend]
  (if (= (backend-type backend) :immutable)
    (create-atom-backend (backend-deref backend))
    backend))

;; =============================================================================
;; Serialization
;; =============================================================================

(defn serialize-backend
  "Serialize immutable backend to EDN string.

  Drops continuations during serialization since closures cannot be serialized.
  Spins will need to be re-executed after deserialization to re-establish continuations."
  [backend]
  (when (= (backend-type backend) :immutable)
    (let [state (backend-deref backend)
          ;; Remove continuations AND listeners — both contain non-serializable
          ;; closures (re-established by re-running spins / re-adding watches /
          ;; re-exporting signals after restore).
          ;; Savepoint sessions, handlers, pending continuations, tasks and
          ;; traces are process-local for the same reason (their portable form
          ;; is produced by the savepoint layer, not by dumping state).
          ;; A keyed loop's children are spins (closures); its body
          ;; re-creates them when it runs again.
          serializable-state (dissoc state :track-subscriptions :await-conts :listeners
                                     :savepoint/session :savepoint/handlers
                                     :savepoint/pending :savepoint/task
                                     :savepoint/ended :savepoint/trace
                                     :savepoint/escrowed
                                     :keyed :keyed/spins)]
      (pr-str {:state serializable-state
               :metadata (:metadata backend)}))))

(defn deserialize-backend
  "Deserialize EDN string to immutable backend.

  Uses incognito to properly deserialize defrecords (Result, SpinNode, SignalNode, etc.).

  Args:
    edn-string - Serialized backend
    read-handlers - Incognito read handlers map

  Returns: ImmutableBackend"
  [edn-string read-handlers]
  (let [{:keys [state metadata]} (read-string-safe read-handlers edn-string)]
    (create-immutable-backend state metadata)))
