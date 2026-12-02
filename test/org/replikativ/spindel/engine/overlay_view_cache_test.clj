(ns org.replikativ.spindel.engine.overlay-view-cache-test
  "The view cache of an OverlayBackend changes the cost of a read and of a
  write. It does not change a result.

  A fork that finishes many spins holds one tombstone for each of them. The
  backend of commit 62f447d built its view again at each transaction and
  walked every tombstone. The current backend keeps the view of each top key
  and applies a change to it.

  The comparison runs the same writes on the current backend and on the
  frozen copy of 62f447d (`state-backend-reference`). Each result, each
  argument of an update fn, each read and the stored overlay must be equal.
  The cost tests count the entities that a build of the view walks."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [org.replikativ.spindel.effects.await :refer [await]]
            [org.replikativ.spindel.engine.context :as ctx]
            [org.replikativ.spindel.engine.core :as ec]
            [org.replikativ.spindel.engine.state-backend :as backend]
            [org.replikativ.spindel.engine.state-backend-reference :as reference]
            [org.replikativ.spindel.spin.core :as spin-core]
            [org.replikativ.spindel.spin.cps :refer [spin]]))

;; =============================================================================
;; The two backends
;; =============================================================================

(def ^:private current
  {:name :current
   :read backend/backend-read
   :write! backend/backend-write!
   :write-2! backend/backend-write-2!
   :deref backend/backend-deref
   :atom backend/create-atom-backend
   :immutable backend/create-immutable-backend
   :overlay backend/create-overlay-backend
   :locality backend/entity-locality
   :deleted @#'backend/deleted})

(def ^:private frozen-copy
  {:name :reference
   :read reference/backend-read
   :write! reference/backend-write!
   :write-2! reference/backend-write-2!
   :deref reference/backend-deref
   :atom reference/create-atom-backend
   :immutable reference/create-immutable-backend
   :overlay reference/create-overlay-backend
   :locality reference/entity-locality
   :deleted @#'reference/deleted})

(def ^:private merged-overlay-state @#'backend/merged-overlay-state)

;; =============================================================================
;; The world of one trial
;; =============================================================================

(defrecord Row [x])

(defn- any-case-compare
  "A total order that does not see the case of a key: `\"A\"` and `\"a\"` are
  one key of the sorted map, and two keys of a hash map."
  [a b]
  (compare (str/lower-case (str a)) (str/lower-case (str b))))

(def ^:private ten-entities
  (into {} (map (fn [i] [(keyword (str "t" i)) {:v i}])) (range 10)))

(def ^:private parent-state
  "`:nodes` is a hash map. `:small` and `:mid` are array maps. Two entities
  more make `:mid` a hash map, and it stays one when it loses them again."
  {:nodes (into {} (map (fn [i] [(keyword (str "n" i)) {:v i}])) (range 12))
   :small {:n0 {:v 0} :n1 {:v 1} :n2 {:v 2}}
   :mid (into (array-map) (map (fn [i] [(keyword (str "m" i)) {:v i}])) (range 7))
   ;; An array map that never grew: it holds more entries than a grown one can.
   :big-array (apply array-map (mapcat (fn [i] [(keyword (str "n" i)) {:v i}]) (range 14)))
   ;; A hash map of the parent under a sorted sparse map of the fork.
   :wide (into {:Alpha {:v 0}} (map (fn [i] [(keyword (str "w" i)) {:v i}])) (range 13))
   :sorted (sorted-map-by any-case-compare "Alpha" {:v 1} "beta" {:v 2})
   :row (->Row 1)
   :flag true})

(def ^:private initial-overlay
  "Two sparse sorted maps: one with metadata under a key that the parent does
  not hold, one over a hash map of the parent."
  {:extra (with-meta (sorted-map-by any-case-compare "b" {:v 2} "a" {:v 1}) {:note 1})
   :wide (sorted-map-by any-case-compare :Alpha {:v 1})})

(def ^:private java-list
  "A key that is equal to the vector `[12]` and has another hash. An array
  map holds the two as one key. A hash map holds them as two keys, and still
  finds one by the other in a slot that holds one entry: the two hashes and
  the hash of `:slot-182` have the same low five bits."
  (java.util.List/of 12))

(defn- slot
  "The slot of the key `k` in the root node of a hash map: the low five bits
  of its hash."
  [k]
  (bit-and (hash k) 31))

(def ^:private keyword-of-slot
  "One keyword for each of the 32 slots."
  (reduce (fn [m i]
            (let [k (keyword (str "k" i))]
              (if (contains? m (slot k)) m (assoc m (slot k) k))))
          {}
          (range 2000)))

(def ^:private top-keys
  "`:NODES` and `:MISSING` are other keys than `:nodes` and `:missing` in a
  plain state, and the same keys in a sorted state."
  [:nodes :NODES :small :mid :big-array :wide :sorted :row :flag :missing :MISSING
   :extra :await-conts :pending-callbacks java-list [12]])

(def ^:private ids
  [:n0 :n1 :n2 :n13 :n14 :n15 :n16 :n17 :n18 :n19 :x :Alpha :alpha :slot-182
   "Alpha" "ALPHA" "beta" 1 java-list [12]])

(def ^:private read-paths
  (vec (concat (map vector top-keys)
               (for [k top-keys id ids] [k id])
               (for [k top-keys id [:n0 :n13 "Alpha"]] [k id :f]))))

(defn- world
  "The backends of one trial. With `sorted-root?` the state of the parent is
  a sorted map that does not see the case of a top key."
  [impl sorted-root?]
  (let [state (if sorted-root?
                (into (sorted-map-by any-case-compare) parent-state)
                parent-state)
        parent ((:atom impl) state)
        fork ((:overlay impl) parent initial-overlay)]
    {:parent parent
     :fork fork
     :nested ((:overlay impl) fork)
     :frozen ((:overlay impl) ((:immutable impl) state))
     :mismatches (atom [])}))

;; =============================================================================
;; What a reader can tell
;; =============================================================================

(defn- kind [v]
  (cond (record? v) :record
        (and (map? v) (sorted? v)) :sorted
        (map? v) :map
        :else :value))

(defn- show
  "`x` as data that two backends can compare: the print with metadata, which
  also gives the order of each map, and the kind of each top value. The name
  of the reference namespace becomes the name of the current one."
  [x]
  [(str/replace (binding [*print-meta* true] (pr-str x))
                "state-backend-reference" "state-backend")
   (kind x)
   (when (map? x) (mapv (fn [[k v]] [k (kind v)]) x))])

(defmacro ^:private attempt [& body]
  `(try (do ~@body)
        (catch Throwable e# [:error (.getName (class e#))])))

(defn- overlay-targets [world]
  (select-keys world [:fork :nested :frozen]))

(defn- check-view!
  "Record a mismatch when the cached view of `target` differs from a build of
  the view without a cache."
  [impl world target]
  (when (= :current (:name impl))
    (let [b (get world target)]
      (when-some [ov (:overlay-atom b)]
        (let [cached (show (backend/backend-deref b))
              built (show (merged-overlay-state
                           (when-some [p (:parent-backend b)] (backend/backend-deref p))
                           @ov
                           (:local-paths b)))]
          (when (not= cached built)
            (swap! (:mismatches world) conj {:target target :cached cached :built built})))))))

(defn- observe [impl world]
  (vec (for [[target b] (overlay-targets world)]
         (do (check-view! impl world target)
             [target
              (attempt (show ((:deref impl) b)))
              (show @(:overlay-atom b))
              (mapv (fn [path] (attempt (show ((:read impl) b path)))) read-paths)
              (let [local? ((:locality impl) b)]
                (vec (for [k top-keys id ids] (attempt (local? k id)))))]))))

;; =============================================================================
;; Operations
;; =============================================================================

(defn- value
  "`v` with the tombstone of `impl` in place of the mark `::tomb`."
  [impl v]
  (cond (= ::tomb v) (:deleted impl)
        (= {:f ::tomb} v) {:f (:deleted impl)}
        (= {:status ::tomb} v) {:status (:deleted impl)}
        :else v))

(defn- edit [impl state [op k a b]]
  (case op
    :put (assoc-in state [k a] (value impl b))
    :drop (if (map? (get state k)) (update state k dissoc a) state)
    :reput (-> state (update k dissoc a) (assoc-in [k a] (value impl b)))
    :set (assoc state k (value impl a))
    :unset (dissoc state k)))

(defn- update-fn [impl kind v]
  (let [v (value impl v)]
    (case kind
      :const (constantly v)
      :nil (constantly nil)
      :keep identity
      :assoc-x #(assoc % :x v)
      :drop-f #(when (map? %) (dissoc % :f)))))

(defn- run-op [impl world [op target & args]]
  (attempt
   (let [b (get world target)]
     (case op
       :whole (let [[edits] args
                    seen (volatile! nil)
                    result ((:write! impl) b []
                                           (fn [state]
                                             (vreset! seen (show state))
                                             (reduce #(edit impl %1 %2) state edits)))]
                [@seen (show result)])
       :path (let [[path kind v] args
                   seen (volatile! nil)
                   f (update-fn impl kind v)
                   result ((:write! impl) b path (fn [cur] (vreset! seen (show cur)) (f cur)))]
               [@seen (show result)])
       :path-2 (let [[path-a path-b kind-a kind-b v] args
                     seen (volatile! nil)
                     fa (update-fn impl kind-a v)
                     fb (update-fn impl kind-b v)]
                 ((:write-2! impl) b path-a path-b
                                   (fn [a c] (vreset! seen (show [a c])) [(fa a) (fb c)]))
                 @seen)
       :read (let [[path] args] (show ((:read impl) b path)))
       :deref (do (check-view! impl world target)
                  (show ((:deref impl) b)))
       :observe (observe impl world)))))

(defn- run
  "The results of `ops` on a new world of `impl`, and a full observation at
  the end. An observation moves the cache, so it runs only where `ops` asks."
  [impl ops sorted-root?]
  (let [w (world impl sorted-root?)
        results (mapv #(run-op impl w %) ops)]
    {:results (conj results (observe impl w))
     :mismatches @(:mismatches w)}))

(defn- first-difference
  "The first place where the results `a` and `b` differ, as the indexes that
  lead to it and the two values."
  [a b]
  (if (and (vector? a) (vector? b) (= (count a) (count b)))
    (some (fn [i]
            (when-some [d (first-difference (nth a i) (nth b i))]
              (update d :at #(cons i %))))
          (range (count a)))
    (when (not= a b) {:at () :current a :reference b})))

(defn- same-as-reference
  "nil when `ops` give the same results on both backends and the cached view
  equals a build. Else the first difference. `sorted-root?` selects the
  sorted state of the parent (`world`)."
  ([ops] (same-as-reference ops false))
  ([ops sorted-root?]
   (let [now (run current ops sorted-root?)
         then (run frozen-copy ops sorted-root?)]
     (cond
       (seq (:mismatches now)) {:cache-differs-from-build (first (:mismatches now))}
       (not= (:results now) (:results then))
       (let [d (first-difference (:results now) (:results then))]
         (assoc d :op (get (vec ops) (first (:at d)) :final-observation)))))))

;; =============================================================================
;; Generators
;; =============================================================================

(def ^:private gen-target
  (gen/frequency [[6 (gen/return :fork)] [2 (gen/return :nested)]
                  [1 (gen/return :frozen)] [2 (gen/return :parent)]]))

(def ^:private gen-overlay-target
  (gen/frequency [[6 (gen/return :fork)] [2 (gen/return :nested)] [1 (gen/return :frozen)]]))

(def ^:private gen-key
  "Most writes go to a few keys, so the fork holds many entities and
  tombstones under each of them: a hash map of the parent (`:nodes`), no
  value of the parent (`:missing`), and array maps of the parent."
  (gen/frequency [[5 (gen/return :nodes)] [4 (gen/return :missing)]
                  [3 (gen/elements [:small :mid :big-array :wide])]
                  [4 (gen/elements top-keys)]]))

(def ^:private gen-id
  (gen/frequency [[6 (gen/elements [:n0 :n1 :n2 :n13 :n14 :n15 :n16 :n17 :n18 :n19 :x])]
                  [2 (gen/elements ids)]]))

(def ^:private gen-entity
  (gen/one-of [(gen/fmap (fn [n] {:v n}) (gen/choose 0 3))
               (gen/elements [nil 7 ::tomb {:f ::tomb} {:f 1} (->Row 2)])]))

(def ^:private gen-top-value
  (gen/elements [{} {:n0 {:v 9}} ten-entities (->Row 5) :disabled nil ::tomb
                 {:status ::tomb}
                 (sorted-map-by any-case-compare "Alpha" {:v 7})]))

(def ^:private gen-edit
  (gen/frequency
   [[5 (gen/tuple (gen/return :put) gen-key gen-id gen-entity)]
    [5 (gen/tuple (gen/return :drop) gen-key gen-id)]
    [2 (gen/tuple (gen/return :reput) gen-key gen-id gen-entity)]
    [1 (gen/tuple (gen/return :set) gen-key gen-top-value)]
    [1 (gen/tuple (gen/return :unset) gen-key)]]))

(def ^:private gen-path
  (gen/frequency
   [[1 (gen/fmap vector gen-key)]
    [4 (gen/fmap vec (gen/tuple gen-key gen-id))]
    [2 (gen/fmap (fn [[k id]] [k id :f]) (gen/tuple gen-key gen-id))]]))

(def ^:private gen-update-kind
  (gen/elements [:const :const :nil :keep :assoc-x :drop-f]))

(def ^:private gen-op
  (gen/frequency
   [[6 (gen/tuple (gen/return :whole) gen-target (gen/vector gen-edit 1 4))]
    [6 (gen/tuple (gen/return :path) gen-target gen-path gen-update-kind gen-entity)]
    [2 (gen/tuple (gen/return :path-2) gen-target gen-path gen-path
                  gen-update-kind gen-update-kind gen-entity)]
    [2 (gen/tuple (gen/return :read) gen-overlay-target gen-path)]
    [1 (gen/tuple (gen/return :deref) gen-overlay-target)]
    [1 (gen/tuple (gen/return :observe) (gen/return :all))]]))

;; =============================================================================
;; The comparison
;; =============================================================================

(deftest random-writes-read-the-same-as-on-the-reference
  (let [result (tc/quick-check
                1500
                (prop/for-all [ops (gen/vector gen-op 1 40)
                               sorted-root? (gen/frequency [[5 (gen/return false)]
                                                            [1 (gen/return true)]])]
                              (nil? (same-as-reference ops sorted-root?)))
                :seed 20261202)]
    (is (:pass? result)
        (when-not (:pass? result)
          (let [[ops sorted-root?] (:smallest (:shrunk result))]
            (pr-str {:ops ops
                     :sorted-root? sorted-root?
                     :difference (same-as-reference ops sorted-root?)}))))))

(deftest named-cases-read-the-same-as-on-the-reference
  (testing "a sorted sparse map of the fork that treats two keywords as one key"
    (is (nil? (same-as-reference
               [[:deref :fork]
                [:path :fork [:wide :alpha] :const {:v 2}]
                [:read :fork [:wide]]
                [:whole :fork [[:put :wide :Alpha {:v 3}]]]
                [:deref :fork]]))))
  (testing "a sorted state of the parent that treats two top keys as one key"
    (is (nil? (same-as-reference
               [[:path :fork [:missing :n0] :const {:v 1}]
                [:path :fork [:MISSING :n1] :const {:v 2}]
                [:deref :fork]
                [:whole :fork [[:put :NODES :n13 {:v 3}]]]
                [:whole :fork [[:drop :nodes :n0]]]
                [:read :fork [:nodes]]]
               true))))
  (testing "an array map of the parent that holds more entries than a grown one"
    (is (nil? (same-as-reference
               [[:deref :fork]
                [:whole :fork [[:put :big-array :x {:v 1}]]]
                [:whole :fork [[:drop :big-array :x]]]
                [:whole :fork [[:put :big-array :n0 {:v 2}]]]
                [:path :fork [:big-array :n1] :nil nil]]))))
  (testing "one entity that comes and goes over no parent value, among many tombstones"
    (is (nil? (same-as-reference
               (vec (concat
                     (mapcat (fn [id] [[:whole :fork [[:put :missing id {:v 1}]]]
                                       [:whole :fork [[:drop :missing id]]]])
                             [:n0 :n1 :n2 :n13 :n14 :n15 :n16 :n17 :n18 :n19])
                     (mapcat (fn [id] [[:whole :fork [[:put :missing id {:v 2}]]]
                                       [:path :fork [:missing :x] :const {:v 3}]
                                       [:read :fork [:missing]]
                                       [:whole :fork [[:drop :missing id]]]
                                       [:path :fork [:missing :x] :nil nil]])
                             [:n19 :n0 :n15 :n2])))))))
  (testing "a key of the parent that is equal to a hidden key and has another hash"
    ;; A Java list and a vector are equal, and their hashes differ. An array
    ;; map finds one by the other; a hash map does not.
    (let [listed (java.util.List/of 1)]
      (is (= [1] listed))
      (is (not= (hash [1]) (hash listed)))
      (is (nil? (same-as-reference
                 (vec (concat
                       (mapcat (fn [id] [[:whole :fork [[:put :small id {:v 1}]]]
                                         [:whole :fork [[:drop :small id]]]])
                               [:n13 :n14 :n15 :n16 :n17 :n18 :n19 :x listed])
                       [[:path :parent [:small [1]] :const :parent]
                        [:read :fork [:small]]
                        [:path :fork [:small :tick] :const 12]
                        [:whole :fork [[:put :small :n13 {:v 2}]]]
                        [:whole :fork [[:drop :small :tick]]]])))))))
  (testing "a live key and a tombstone of the fork that are equal with other hashes"
    ;; Seven keyword keys in the parent (`:mid`). The live Java list makes
    ;; eight entries, the next keyword turns the array map into a hash map,
    ;; and the tombstone of the equal vector then does not find the list.
    (let [listed (java.util.List/of 1)]
      (is (nil? (same-as-reference
                 (vec (concat
                       (mapcat (fn [id] [[:whole :fork [[:put :mid id {:v 1}]]]
                                         [:whole :fork [[:drop :mid id]]]])
                               [:n13 :n14 :n15 :n16 :n17 :n18 :n19 :x :n0])
                       [[:whole :fork [[:put :mid [1] {:v 2}]]]
                        [:whole :fork [[:drop :mid [1]]]]
                        [:whole :fork [[:put :mid listed :live]]]
                        [:read :fork [:mid]]
                        [:whole :fork [[:put :mid :n13 {:v 3}]]]
                        [:whole :fork [[:put :mid :n14 {:v 4}]]]
                        [:path :fork [:mid :n15] :const {:v 5}]])))))))
  (testing "a Java list of the parent and a tombstone of the equal vector"
    (let [listed (java.util.List/of 1)]
      (is (nil? (same-as-reference
                 (vec (concat
                       [[:path :parent [:small listed] :const :parent]
                        [:whole :fork [[:put :small [1] {:v 1}]]]
                        [:whole :fork [[:drop :small [1]]]]]
                       (mapcat (fn [id] [[:whole :fork [[:put :small id {:v 1}]]]
                                         [:read :fork [:small]]])
                               [:n13 :n14 :n15 :n16 :n17 :n18 :n19])
                       [[:whole :fork [[:drop :small :n13]]]
                        [:path :fork [:small :n13] :const {:v 2}]])))))))
  (testing "two top keys that are equal with other hashes"
    (let [listed (java.util.List/of 1)]
      (is (nil? (same-as-reference
                 [[:path :parent [listed :p] :const 0]
                  [:path :fork [listed :from-list] :const 1]
                  [:path :fork [[1] :from-vec] :const 2]
                  [:deref :fork]
                  [:read :fork [listed]]
                  [:read :fork [[1]]]
                  [:whole :fork [[:put listed :n0 3]]]
                  [:read :fork [listed]]
                  [:deref :fork]])))))
  (testing "a Java list in a hash map of the parent and a tombstone of the equal vector"
    ;; A hash map finds the list by the vector while the two share a slot
    ;; that holds one entry. A keyword of the same slot splits it.
    (is (= (slot [12]) (slot java-list) (slot :slot-182)))
    (is (nil? (same-as-reference
               [[:whole :fork [[:put :nodes [12] {:v 1}]]]
                [:whole :fork [[:drop :nodes [12]]]]
                [:path :parent [:nodes java-list] :const :parent]
                [:read :fork [:nodes java-list]]
                [:deref :fork]
                [:whole :fork [[:put :nodes :slot-182 :new]]]
                [:whole :fork [[:put :nodes :n13 {:v 2}]]]
                [:read :fork [:nodes java-list]]
                [:path :fork [:nodes :n14] :const {:v 3}]
                [:read :fork [:nodes]]]))))
  (testing "a Java list in a full replacement of the fork"
    (let [others (vals (dissoc keyword-of-slot (slot java-list)))
          fifteen (take 15 others)
          whole (into {java-list :java} (map (fn [k] [k {:v 1}])) fifteen)]
      (is (instance? clojure.lang.PersistentHashMap whole))
      (is (nil? (same-as-reference
                 (vec (concat
                       [[:path :fork [:nodes] :const whole]
                        [:deref :fork]]
                       (map (fn [k] [:whole :fork [[:drop :nodes k]]]) (take 10 fifteen))
                       [[:read :fork [:nodes [12]]]
                        [:whole :fork [[:put :nodes (nth others 15) {:v 2}]]]
                        [:read :fork [:nodes [12]]]
                        [:read :fork [:nodes java-list]]
                        [:whole :fork [[:put :nodes :slot-182 {:v 3}]]]
                        [:read :fork [:nodes [12]]]
                        [:path :fork [:nodes (nth others 16)] :const {:v 4}]
                        [:read :fork [:nodes]]])))))))
  (testing "one transaction that writes a keyword id and a Java list into a full replacement"
    (let [others (vals (dissoc keyword-of-slot (slot java-list)))
          fifteen (take 15 others)
          whole (into {} (map (fn [k] [k {:v 1}])) fifteen)]
      (is (instance? clojure.lang.PersistentHashMap whole))
      (is (nil? (same-as-reference
                 (vec (concat
                       [[:path :fork [:nodes] :const whole]
                        [:deref :fork]
                        [:whole :fork [[:put :nodes (first fifteen) {:v 2}]]]
                        [:whole :fork [[:put :nodes (second fifteen) {:v 3}]
                                       [:put :nodes java-list :java]]]]
                       (map (fn [k] [:whole :fork [[:drop :nodes k]]]) (take 10 fifteen))
                       [[:whole :fork [[:put :nodes (nth others 15) {:v 4}]]]
                        [:read :fork [:nodes [12]]]
                        [:read :fork [:nodes java-list]]
                        [:whole :fork [[:put :nodes (nth others 16) {:v 5}]]]
                        [:path-2 :fork [:nodes (nth others 17) :f] [:nodes [12] :f] :const :const 6]
                        [:read :fork [:nodes]]])))))))
  (testing "two ids with the same hash: one goes and comes back"
    (is (= (hash :spin-83367) (hash :spin-128690)))
    (doseq [k [:nodes :missing :small :mid]]
      (is (nil? (same-as-reference
                 [[:whole :fork [[:put k :spin-83367 {:v 1}]]]
                  [:whole :fork [[:put k :spin-128690 {:v 2}]]]
                  [:deref :fork]
                  [:whole :fork [[:drop k :spin-83367]]]
                  [:whole :fork [[:put k :spin-83367 {:v 3}]]]
                  [:deref :fork]
                  [:whole :fork [[:drop k :spin-83367]]]
                  [:path :fork [k :spin-83367] :const {:v 4}]]))
          (str "under " k))))
  (testing "two ids with the same hash: the fork hides the one of the parent and puts it back"
    (is (nil? (same-as-reference
               [[:path :parent [:nodes :spin-83367] :const {:v 1}]
                [:path :parent [:nodes :spin-128690] :const {:v 2}]
                [:deref :fork]
                [:whole :fork [[:drop :nodes :spin-83367]]]
                [:whole :fork [[:put :nodes :spin-83367 {:v 3}]]]
                [:deref :fork]
                [:whole :fork [[:drop :nodes :spin-83367]]]
                [:path :fork [:nodes :spin-83367] :const {:v 4}]
                [:path-2 :fork [:nodes :spin-128690 :f] [:nodes :spin-83367 :f] :const :const 5]]))))
  (testing "several entities that come and go over a small map of the parent"
    (is (nil? (same-as-reference
               (vec (concat
                     (mapcat (fn [id] [[:whole :fork [[:put :small id {:v 1}]]]
                                       [:whole :fork [[:drop :small id]]]])
                             [:n13 :n14 :n15 :n16 :n17 :n18 :n19 :x :n0 :n1])
                     [[:whole :fork [[:put :small :n19 {:v 2}]]]
                      [:whole :fork [[:put :small :n13 {:v 2}]]]
                      [:path :fork [:small :n16] :const {:v 2}]
                      [:whole :fork [[:put :small :n0 {:v 2}]]]
                      [:read :fork [:small]]
                      [:whole :fork [[:drop :small :n13] [:put :small :x {:v 2}]]]
                      [:whole :fork [[:put :small :n1 {:v 2}]]]]))))))
  (testing "two keys of a hash map that are one key of the sorted parent map"
    (is (nil? (same-as-reference
               [[:path :fork [:sorted "A"] :const {:v 1}]
                [:path :fork [:sorted "a"] :const {:v 2}]
                [:deref :fork]
                [:whole :fork [[:put :sorted "A" {:v 3}]]]
                [:read :fork [:sorted]]]))))
  (testing "a record of the parent whose field the fork hides and puts back"
    (is (nil? (same-as-reference
               [[:deref :fork]
                [:whole :fork [[:drop :row :x]]]
                [:whole :fork [[:put :row :x 4]]]
                [:read :fork [:row]]]))))
  (testing "an entity of a small map removed and added again keeps its place"
    (is (nil? (same-as-reference
               [[:whole :fork [[:put :missing :a {:v 1}]]]
                [:whole :fork [[:put :missing :b {:v 2}]]]
                [:whole :fork [[:put :missing :c {:v 3}]]]
                [:whole :fork [[:drop :missing :a]]]
                [:whole :fork [[:put :missing :a {:v 4}]]]
                [:whole :fork [[:put :missing :d {:v 5}]]]]))))
  (testing "the first tombstone changes how a value that holds the mark reads"
    (is (nil? (same-as-reference
               [[:whole :fork [[:set :missing {:status ::tomb}]]]
                [:deref :fork]
                [:whole :fork [[:drop :nodes :n0]]]
                [:deref :fork]]))))
  (testing "an entity written under a key that holds a scalar in the parent"
    (is (nil? (same-as-reference
               [[:deref :fork]
                [:path :fork [:flag :x] :const 4]
                [:whole :fork [[:put :nodes :n13 {:v 1}]]]]))))
  (testing "a sparse sorted map with metadata and no parent value"
    (is (nil? (same-as-reference
               [[:deref :fork]
                [:path :fork [:extra "c"] :const {:v 3}]
                [:read :fork [:extra]]
                [:deref :fork]]))))
  (testing "a new top key of the overlay changes the order of the top keys of the view"
    (is (nil? (same-as-reference
               [[:path :fork [:missing] :const {:v 0}]
                [:path :fork [:pending-callbacks :n0] :const {:v 0}]
                [:whole :fork [[:put :await-conts :n0 {:v 0}]]]
                [:path :fork [:small :n0] :const {:v 0}]
                [:path-2 :fork [:flag :n0] [:nodes] :const :const {:v 0}]
                [:whole :fork [[:reput :sorted :n0 {:v 0}] [:unset :nodes]]]
                [:whole :fork [[:set :row {}]]]]))))
  (testing "a top key that the fork removes and adds again"
    (is (nil? (same-as-reference
               [[:whole :frozen [[:unset :nodes]]]
                [:whole :frozen [[:put :nodes :n0 {:v 0}]]]]))))
  (testing "a two-path write that replaces the whole map and writes one entity of it"
    (is (nil? (same-as-reference
               [[:whole :fork [[:put :nodes :n0 {:v 1}]]]
                [:path-2 :fork [:nodes] [:nodes :n1] :nil :const {:v 0}]]))))
  (testing "an array map of the parent that grows into a hash map and shrinks again"
    (is (nil? (same-as-reference
               [[:whole :fork [[:put :mid :n13 {:v 1}]]]
                [:whole :fork [[:put :mid :n14 {:v 2}]]]
                [:whole :fork [[:put :mid :x {:v 3}]]]
                [:path :fork [:mid :n0] :const {:v 4}]
                [:whole :fork [[:drop :mid :n13]]]
                [:whole :fork [[:drop :mid :n14]]]
                [:path :fork [:mid :x] :nil nil]
                [:whole :fork [[:drop :mid :x] [:drop :mid :n0]]]
                [:whole :fork [[:put :mid :n13 {:v 5}]]]]))))
  (testing "an entity removed and created again many times"
    (is (nil? (same-as-reference
               (vec (mapcat (fn [i]
                              [[:whole :fork [[:put :nodes :n13 {:v i}]]]
                               [:path :fork [:nodes :n14 :f] :const i]
                               [:whole :fork [[:drop :nodes :n13] [:drop :nodes :n1]]]
                               [:path-2 :fork [:nodes :n1 :f] [:pending-callbacks :x] :const :const i]
                               [:read :fork [:nodes]]])
                            (range 30))))))))

;; =============================================================================
;; The order of a hash map
;; =============================================================================

(deftest hash-map-order-is-the-iteration-order-of-a-hash-map
  (let [hash-map-order @#'backend/hash-map-order
        spin-keys (mapv #(keyword (str "spin-" %)) (range 60000))
        ;; A hash map keeps two keys with the same hash in the order of their
        ;; writes. The function gives no order for them.
        distinct-hash (->> spin-keys (group-by hash) vals (filter #(= 1 (count %))) (map first))]
    (testing "two keys with the same 32-bit hash have no order"
      (is (= (hash :spin-83367) (hash :spin-128690)))
      (is (zero? (hash-map-order :spin-83367 :spin-128690))))
    (testing "the order does not depend on the size or on the history of the map"
      (doseq [n [9 40 700 20000]]
        (let [ks (take n distinct-hash)
              grown (into {} (map (fn [k] [k 1])) ks)
              ;; another history: more keys in another order, then removed
              shrunk (reduce dissoc
                             (into {} (map (fn [k] [k 1])) (reverse (take (* 2 n) distinct-hash)))
                             (drop n (take (* 2 n) distinct-hash)))]
          (is (instance? clojure.lang.PersistentHashMap grown))
          (is (= (sort hash-map-order ks) (keys grown)))
          (is (= (sort hash-map-order ks) (keys shrunk)))
          (is (= (keys grown) (map first (reduce-kv (fn [acc k v] (conj acc [k v])) [] grown)))))))))

;; =============================================================================
;; The cost
;; =============================================================================

(defn- walked-tombstones
  "Run `thunk`. Return the number of tombstones that the builds of a view
  walked. A build of the node map of a fork walks each tombstone in it."
  [thunk]
  (let [walked (atom 0)
        merge-top-key @#'backend/merge-top-key
        merge-entity-overlay @#'backend/merge-entity-overlay
        deleted @#'backend/deleted
        size #(if (map? %) (count (filter (fn [v] (= deleted v)) (vals %))) 0)]
    (with-redefs-fn
      {#'backend/merge-top-key
       (fn [state tomb? top-key base overlay-value]
         (swap! walked + (size overlay-value))
         (merge-top-key state tomb? top-key base overlay-value))
       #'backend/merge-entity-overlay
       (fn [parent-value overlay-value]
         (swap! walked + (size overlay-value))
         (merge-entity-overlay parent-value overlay-value))}
      thunk)
    @walked))

(def ^:private node {:result 1 :dirty? false})

(defn- spin-ids [prefix n]
  (mapv #(keyword (str prefix "-" %)) (range n)))

(defn- fork-with-tombstones
  "A fork of a live parent with `parent-n` nodes. The fork created and
  removed `tombstone-n` nodes of its own, so it holds a tombstone for each."
  [parent-n tombstone-n]
  (let [parent (backend/create-atom-backend
                {:nodes (into {} (map (fn [id] [id node])) (spin-ids "root" parent-n))
                 :other {:a 1}})
        fork (backend/create-overlay-backend parent)
        dead (spin-ids "dead" tombstone-n)]
    (backend/backend-write! fork [] #(update % :nodes into (map (fn [id] [id node])) dead))
    (backend/backend-write! fork [] #(update % :nodes (fn [nodes] (apply dissoc nodes dead))))
    (backend/backend-write! fork [:nodes :live] (constantly node))
    {:parent parent :fork fork}))

(deftest a-write-does-not-walk-the-tombstones
  (let [{:keys [parent fork]} (fork-with-tombstones 5000 10000)
        tombstones (count (filter keyword? (vals (:nodes @(:overlay-atom fork)))))]
    (is (= 10000 tombstones))
    (backend/backend-deref fork)
    (testing "a transaction that changes a fork-local key"
      (is (zero? (walked-tombstones
                  #(dotimes [i 1000]
                     (backend/backend-write! fork [] (fn [s] (assoc s :pending-callbacks {:x i}))))))))
    (testing "a transaction that changes one node"
      (is (zero? (walked-tombstones
                  #(dotimes [i 1000]
                     (backend/backend-write! fork [] (fn [s] (assoc-in s [:nodes :live :result] i))))))))
    (testing "a transaction that creates a node and a transaction that removes it"
      (is (zero? (walked-tombstones
                  #(dotimes [i 1000]
                     (let [id (keyword (str "spin-" i))]
                       (backend/backend-write! fork [] (fn [s] (assoc-in s [:nodes id] node)))
                       (backend/backend-write! fork [] (fn [s] (update s :nodes dissoc id)))))))))
    (testing "a path write of one node, then a transaction"
      (is (zero? (walked-tombstones
                  #(dotimes [i 1000]
                     (backend/backend-write! fork [:nodes :live :result] (constantly i))
                     (backend/backend-write! fork [:engine/pending] (constantly [i]))
                     (backend/backend-write! fork [] (fn [s] (assoc s :pending-callbacks {:x i}))))))))
    (testing "a two-path write of one node and a fork-local key, then a read of the state"
      (is (zero? (walked-tombstones
                  #(dotimes [i 1000]
                     (backend/backend-write-2! fork [:nodes :live :result] [:pending-callbacks :x]
                                               (fn [_ _] [i i]))
                     (backend/backend-deref fork))))))
    (testing "a read of the whole node map"
      (is (zero? (walked-tombstones
                  #(dotimes [i 1000]
                     (backend/backend-write! fork [:nodes :live :result] (constantly i))
                     (backend/backend-read fork [:nodes]))))))
    (testing "a parent write under another key"
      (is (zero? (walked-tombstones
                  #(dotimes [i 1000]
                     (backend/backend-write! parent [:other :a] (constantly i))
                     (backend/backend-write! fork [] (fn [s] (assoc s :pending-callbacks {:x i}))))))))
    (testing "a parent write of a node: the fork builds its node map once"
      (let [held (count (filter keyword? (vals (:nodes @(:overlay-atom fork)))))]
        (is (= held (walked-tombstones
                     #(do (backend/backend-write! parent [:nodes :root-1 :result] (constantly 2))
                          (dotimes [i 100]
                            (backend/backend-write! fork [] (fn [s] (assoc-in s [:nodes :live :result] i))))))))))
    (testing "the fork still hides what it removed and follows the parent"
      (is (= 2 (backend/backend-read fork [:nodes :root-1 :result])))
      (is (nil? (backend/backend-read fork [:nodes :dead-1])))
      (is (= (+ 5000 1) (count (backend/backend-read fork [:nodes]))))
      (backend/backend-write! parent [:nodes :dead-1] (constantly node))
      (is (nil? (backend/backend-read fork [:nodes :dead-1])))
      (is (not (contains? (:nodes (backend/backend-deref fork)) :dead-1))))))

(deftest ten-thousand-finished-spins-keep-the-cost-of-a-write
  (testing "each spin is a node that the fork creates and removes"
    (let [parent (backend/create-atom-backend
                  {:nodes (into {} (map (fn [id] [id node])) (spin-ids "root" 100))
                   :spins-meta (into {} (map (fn [id] [id {:m 1}])) (spin-ids "root" 100))})
          fork (backend/create-overlay-backend parent)
          finish-spin (fn [id]
                        (backend/backend-write! fork [] #(-> %
                                                             (assoc-in [:nodes id] node)
                                                             (assoc-in [:spins-meta id] {:m 1})))
                        (backend/backend-write! fork [:nodes id :result] (constantly 2))
                        (backend/backend-write! fork [] #(-> %
                                                             (update :nodes dissoc id)
                                                             (update :spins-meta dissoc id))))
          walked (walked-tombstones #(run! finish-spin (spin-ids "spin" 10000)))
          overlay @(:overlay-atom fork)]
      (is (= 10000 (count (filter keyword? (vals (:nodes overlay)))))
          "the tombstones stay: they hide a later parent node with the same id")
      (is (< walked 100)
          "the builds of the view walk a fixed number of entities, not one per tombstone")
      (is (= 100 (count (:nodes (backend/backend-deref fork)))))
      (is (= (merged-overlay-state (backend/backend-deref parent) overlay (:local-paths fork))
             (backend/backend-deref fork))))))

;; =============================================================================
;; Real spins
;; =============================================================================

(defn- run-spins!
  "Create `n` spins in `context` and wait for each. Return the spins."
  [context n]
  (ec/with-context context
    (mapv (fn [i]
            (let [s (spin-core/make-spin (fn [resolve _reject] (resolve i)))]
              (deref s 5000 :timeout)
              s))
          (range n))))

(defn- node-tombstones [context]
  (count (filter keyword? (vals (:nodes @(:overlay-atom (:backend context)))))))

(defn- run-awaiting-spins!
  "Create `n` spins in `context` that each await a spin of their own, and
  wait for each. An await records a dependency under `:spin-tracking` and
  removes it again."
  [context n]
  (ec/with-context context
    (dotimes [i n]
      (deref (spin (inc (await (spin i)))) 5000 :timeout))))

(defn- held-tombstones
  "The tombstones that the overlay of `context` holds under all top keys."
  [context]
  (let [deleted @#'backend/deleted]
    (reduce + (for [v (vals @(:overlay-atom (:backend context)))
                    :when (and (map? v) (not (record? v)))]
                (count (filter #(= deleted %) (vals v)))))))

(deftest finished-awaits-of-a-fork-do-not-slow-the-next-spins
  (doseq [kept-in-root [0 50]]
    (testing (str "the root keeps " kept-in-root " spins")
      (let [root (ctx/create-execution-context)]
        (try
          (let [kept (run-spins! root kept-in-root)
                fork (ctx/fork-context root)]
            (run-awaiting-spins! fork 1500)
            (loop [attempts 150]
              (when (and (pos? attempts) (< (held-tombstones fork) 2000))
                (System/gc)
                (Thread/sleep 20)
                (recur (dec attempts))))
            (let [held (held-tombstones fork)
                  walked (walked-tombstones #(run-awaiting-spins! fork 200))]
              (is (>= held 2000) "the fork holds the tombstones of the finished spins")
              (is (< walked (* 20 held))
                  (str "200 spins walk the tombstones in fewer than 20 builds: " walked))
              (is (= kept-in-root (count kept)))))
          (finally
            (ctx/stop-context! root)))))))

(deftest finished-spins-of-a-fork-do-not-slow-the-next-spins
  (let [root (ctx/create-execution-context)]
    (try
      ;; The root keeps its spins, so its node map is a hash map, as in a
      ;; daemon. Over an array map of the parent the fork builds its node map
      ;; at each change while that map holds eight entries or fewer.
      (let [kept (run-spins! root 50)
            fork (ctx/fork-context root)]
        ;; Nothing holds these spins. The cleaner removes their nodes, and the
        ;; fork keeps a tombstone for each.
        (run-spins! fork 3000)
        (loop [attempts 150]
          (when (and (pos? attempts) (< (node-tombstones fork) 1500))
            (System/gc)
            (Thread/sleep 20)
            (recur (dec attempts))))
        (let [held (node-tombstones fork)
              walked (walked-tombstones #(run-spins! fork 300))]
          (is (>= held 1500) "the fork holds the tombstones of the finished spins")
          (is (< walked (* 20 held))
              (str "300 spins walk the tombstones in fewer than 20 builds; the "
                   "backend of 62f447d ran about 7 builds for each spin"))
          (is (= 50 (count kept)))))
      (finally
        (ctx/stop-context! root)))))
