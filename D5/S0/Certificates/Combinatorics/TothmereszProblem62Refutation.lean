/- GID: D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/TothmereszProblem62Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.claim; result=D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.result; claim=D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.claim
   digest: A five-hyperedge ribbon hypergraph refutes Problem 62 for computation-tree minimum activity. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! Tóthmérész, Electron. J. Combin. 33(4), P4.7, Definitions 3, 6, 17, 22, 26, 28
and Problem 62 (doi:10.37236/13306). The two finite node classes are independently labelled.
Distinct emerald labels can have identical violet neighborhoods. -/

set_option autoImplicit false

namespace D5.S0.Certificates.Combinatorics.TothmereszProblem62Refutation

open Function

private abbrev Incidence (m n : ℕ) := Fin m × Fin n
private abbrev Vertex (m n : ℕ) := Fin m ⊕ Fin n
-- True denotes the emerald endpoint, false the violet endpoint.
private abbrev Dart (m n : ℕ) := Bool × Incidence m n
private abbrev Weight (m : ℕ) := Fin m → ℤ

private def graph {m n : ℕ} (edges : Finset (Incidence m n)) : SimpleGraph (Vertex m n) where
  Adj
    | .inl e, .inr v | .inr v, .inl e => (e, v) ∈ edges
    | _, _ => False
  symm := by
    constructor
    rintro (e | v) (f | w) <;> exact id
  loopless := by
    constructor
    rintro (e | v) <;> exact id

private def incidenceEmbedding {m n : ℕ} : Incidence m n ↪ Sym2 (Vertex m n) where
  toFun p := s(Sum.inl p.1, Sum.inr p.2)
  inj' := by
    rintro ⟨e, v⟩ ⟨f, w⟩ h
    change s(Sum.inl e, Sum.inr v) = s(Sum.inl f, Sum.inr w) at h
    simpa [Sym2.mk_eq_mk_iff] using h

private theorem graph_edge_card {m n : ℕ} (edges : Finset (Incidence m n)) :
    Nat.card (graph edges).edgeSet = edges.card := by
  classical
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  suffices (graph edges).edgeFinset = edges.map incidenceEmbedding by rw [this, Finset.card_map]
  ext a
  induction a using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    have embedding_apply (e : Fin m) (v : Fin n) :
        incidenceEmbedding (e, v) = s(Sum.inl e, Sum.inr v) := rfl
    rcases u with e | u <;> rcases v with f | v <;>
      simp [graph, embedding_apply, and_comm, eq_comm]

/-- The incidence graph, its two local neighbor rotations and a based dart. -/
private structure Ribbon (m n : ℕ) where
  incidences : Finset (Incidence m n)
  connected : (graph incidences).Connected
  emerald : Fin m → List (Fin n)
  violet : Fin n → List (Fin m)
  emerald_nodup : ∀ e, (emerald e).Nodup
  violet_nodup : ∀ v, (violet v).Nodup
  mem_emerald : ∀ e v, v ∈ emerald e ↔ (e, v) ∈ incidences
  mem_violet : ∀ e v, e ∈ violet v ↔ (e, v) ∈ incidences
  base : Dart m n
  base_mem : base.2 ∈ incidences

private def Spanning {m n : ℕ} (H : Ribbon m n) (T : Finset (Incidence m n)) : Prop :=
  T ⊆ H.incidences ∧ (graph T).IsTree

private def degree {m n : ℕ} (T : Finset (Incidence m n)) (e : Fin m) : ℕ :=
  (T.filter fun p => p.1 = e).card

private def Represents {m n : ℕ} (T : Finset (Incidence m n)) (h : Weight m) : Prop :=
  ∀ e, (degree T e : ℤ) = h e + 1

private def Hypertree {m n : ℕ} (H : Ribbon m n) (h : Weight m) : Prop :=
  ∃ T, Spanning H T ∧ Represents T h

private def nextNeighbor {α : Type} [DecidableEq α] (rotation : List α) (x : α) : α :=
  rotation[((rotation.idxOf x + 1) % rotation.length)]?.getD x

private def step {m n : ℕ} (H : Ribbon m n) (T : Finset (Incidence m n))
    (d : Dart m n) : Dart m n :=
  let (side, e, v) := d
  let nextSide := if (e, v) ∈ T then !side else side
  if nextSide then (true, e, nextNeighbor (H.emerald e) v)
  else (false, nextNeighbor (H.violet v) e, v)

private def tourOfLength {m n : ℕ} (H : Ribbon m n) (T : Finset (Incidence m n))
    (length : ℕ) : List (Dart m n) :=
  (List.range length).map fun i => (step H T)^[i] H.base

private def IsTour {m n : ℕ} (H : Ribbon m n) (T : Finset (Incidence m n))
    (tour : List (Dart m n)) : Prop :=
  tour ≠ [] ∧ tour.Nodup ∧ tour = tourOfLength H T tour.length ∧
    (step H T)^[tour.length] H.base = H.base

private def EmeraldFirst {m n : ℕ} (omitted : Finset (Incidence m n))
    (tour : List (Dart m n)) : Prop :=
  ∀ p ∈ omitted, tour.idxOf (true, p) < tour.idxOf (false, p) ∧ (false, p) ∈ tour

private def Jaeger {m n : ℕ} (H : Ribbon m n) (T : Finset (Incidence m n))
    (tour : List (Dart m n)) : Prop :=
  Spanning H T ∧ IsTour H T tour ∧ EmeraldFirst (H.incidences \ T) tour

private def embeddingOrder {m n : ℕ} (tour : List (Dart m n)) : List (Fin m) :=
  (tour.filterMap fun d => if d.1 then some d.2.1 else none).eraseDups

private abbrev Before {m : ℕ} (order : List (Fin m)) (a b : Fin m) : Prop :=
  order.idxOf a < order.idxOf b

private def transfer {m : ℕ} (h : Weight m) (source target : Fin m) : Weight m :=
  fun e => h e - (if e = source then 1 else 0) + (if e = target then 1 else 0)

private inductive Direction
  | internal
  | external

private def exchange {m : ℕ} (direction : Direction) (h : Weight m) (e f : Fin m) : Weight m :=
  match direction with
  | .internal => transfer h e f
  | .external => transfer h f e

private def active {m n : ℕ} (H : Ribbon m n) (direction : Direction) (h : Weight m)
    (order : List (Fin m)) : Set (Fin m) :=
  {e | ∀ f, Before order f e → ¬ Hypertree H (exchange direction h e f)}

private def IsRank {m n : ℕ} (H : Ribbon m n) (rank : Fin m → ℕ) : Prop :=
  (∀ h, Hypertree H h → ∀ e, 0 ≤ h e ∧ h e ≤ rank e) ∧
    (∀ e, ∃ h, Hypertree H h ∧ h e = rank e)

private inductive DecisionTree {m : ℕ} (rank : Fin m → ℕ) where
  | leaf
  | node (label : Fin m) (child : Fin (rank label + 1) → DecisionTree rank)

private def DecisionTree.Valid {m : ℕ} {rank : Fin m → ℕ} :
    DecisionTree rank → Finset (Fin m) → Prop
  | .leaf, remaining => remaining = ∅
  | .node e child, remaining =>
      e ∈ remaining ∧ ∀ i, (child i).Valid (remaining.erase e)

-- The fallback only totalizes the order on vectors outside the rank bounds.
private def childIndex {m : ℕ} (rank : Fin m → ℕ) (h : Weight m) (e : Fin m) :
    Fin (rank e + 1) :=
  if bound : (h e).toNat ≤ rank e then ⟨(h e).toNat, Nat.lt_succ_of_le bound⟩ else 0

private def DecisionTree.order {m : ℕ} {rank : Fin m → ℕ} (h : Weight m) :
    DecisionTree rank → List (Fin m)
  | .leaf => []
  | .node e child => e :: (child (childIndex rank h e)).order h

private theorem DecisionTree.order_perm {m : ℕ} {rank : Fin m → ℕ}
    (h : Weight m) (tree : DecisionTree rank) (remaining : Finset (Fin m))
    (hv : tree.Valid remaining) : (tree.order h).Perm remaining.toList := by
  induction tree generalizing remaining with
  | leaf => simp [DecisionTree.Valid] at hv; simp [hv, DecisionTree.order]
  | node e child ih =>
    obtain ⟨he, hchild⟩ := hv
    let i := childIndex rank h e
    have hp := ih i (remaining.erase e) (hchild i)
    apply (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).2
    · intro q
      change q ∈ e :: (child i).order h ↔ q ∈ remaining.toList
      simp [hp.mem_iff, Finset.mem_erase]
      grind
    · change (e :: (child i).order h).Nodup
      simp [hp.mem_iff, hp.nodup_iff, Finset.nodup_toList]

private structure DecisionOrders {m : ℕ} (orders : Weight m → List (Fin m)) where
  permutation : ∀ h, (orders h).Perm (List.finRange m)
  root : Fin m
  first : ∀ h, (orders h).head? = some root
  second : ∀ h k, h root = k root → (orders h)[1]? = (orders k)[1]?

private def DecisionTree.necessary {m : ℕ} {rank : Fin m → ℕ} (tree : DecisionTree rank)
    (positive : 0 < m) (hv : tree.Valid Finset.univ) :
    DecisionOrders (fun h => tree.order h) := by
  have hp (h : Weight m) : (tree.order h).Perm (List.finRange m) := by
    refine (tree.order_perm h _ hv).trans ?_
    exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange m)).2
      (by simp)
  cases tree with
  | leaf =>
    have hlen := (hp (fun _ => 0)).length_eq
    simp [DecisionTree.order] at hlen
    omega
  | node e child =>
    refine ⟨hp, e, fun _ => rfl, ?_⟩
    intro h k he
    simp only [DecisionTree.order, List.getElem?_cons_succ]
    have hi : childIndex rank h e = childIndex rank k e := by simp [childIndex, he]
    rw [hi]
    cases child (childIndex rank k e) <;> rfl

private def Matches {m n : ℕ} (H : Ribbon m n)
    (orders : Weight m → List (Fin m)) : Prop :=
  ∀ T tour h, Jaeger H T tour → Represents T h →
    active H .internal h (orders h) = active H .internal h (embeddingOrder tour) ∧
    active H .external h (orders h) = active H .external h (embeddingOrder tour)

/-- A literal decision tree realizes both activity sets on every hypertree.
Agreement is imposed on every representing emerald Jaeger tour. The paper's
Theorem 24 identifies that representative with its unique Jaeger tree. -/
def claim : Prop :=
  ∀ (m n : ℕ) (H : Ribbon m n), ∃ (rank : Fin m → ℕ) (tree : DecisionTree rank),
    IsRank H rank ∧ tree.Valid Finset.univ ∧ Matches H (fun h => tree.order h)

private instance {m n : ℕ} (edges : Finset (Incidence m n)) :
    DecidableRel (graph edges).Adj := by
  rintro (e | u) (f | v) <;> simp only [graph] <;> infer_instance

private def reachableVertices {m n : ℕ} (edges : Finset (Incidence m n))
    (root : Vertex m n) : ℕ → List (Vertex m n)
  | 0 => [root]
  | k + 1 =>
    let visited := reachableVertices edges root k
    let vertices : List (Vertex m n) :=
      (List.finRange m).map Sum.inl ++ (List.finRange n).map Sum.inr
    vertices.filter fun u => visited.contains u || visited.any (fun v => decide ((graph edges).Adj v u))

private theorem reachableVertices_sound {m n : ℕ} (edges : Finset (Incidence m n))
    (root : Vertex m n) (k : ℕ) (u : Vertex m n) (h : u ∈ reachableVertices edges root k) :
    (graph edges).Reachable root u := by
  induction k generalizing u with
  | zero =>
    simp [reachableVertices] at h
    subst u
    exact SimpleGraph.Reachable.rfl
  | succ k ih =>
    simp only [reachableVertices, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
      List.any_eq_true, decide_eq_true_eq] at h
    rcases h.2 with h | ⟨v, hv, ha⟩
    · exact ih u h
    · exact (ih v hv).trans ha.reachable

private theorem connected_of_check {m n : ℕ} (edges : Finset (Incidence m n))
    (root : Vertex m n) (k : ℕ) (h : ∀ u, u ∈ reachableVertices edges root k) :
    (graph edges).Connected := by
  let : Nonempty (Vertex m n) := ⟨root⟩
  exact SimpleGraph.Connected.mk (fun u v => (reachableVertices_sound edges root k u (h u)).symm.trans
    (reachableVertices_sound edges root k v (h v)))

private abbrev E := Fin 5
private abbrev V := Fin 4

private def emeraldRotation : E → List V :=
  ![[0, 1], [0, 3, 2], [1, 3, 2], [2, 3], [0, 1]]

private def violetRotation : V → List E :=
  ![[0, 4, 1], [0, 2, 4], [1, 2, 3], [2, 3, 1]]

private def incidences : Finset (Incidence 5 4) :=
  {(0, 0), (0, 1), (1, 0), (1, 3), (1, 2), (2, 1), (2, 3), (2, 2),
   (3, 2), (3, 3), (4, 0), (4, 1)}

private def witness : Ribbon 5 4 where
  incidences := incidences
  connected := connected_of_check incidences (.inl 0) 5 (by decide +kernel)
  emerald := emeraldRotation
  violet := violetRotation
  emerald_nodup := by decide +kernel
  violet_nodup := by decide +kernel
  mem_emerald := by decide +kernel
  mem_violet := by decide +kernel
  base := (true, 1, 0)
  base_mem := by decide +kernel

-- Each row gives the omitted incidences of one selected Jaeger tree.
-- Emerald indices stand for a through e and violet indices stand for u through x.
private def tree (row : Fin 8) : Finset (Incidence 5 4) :=
  incidences \ (![
    {(0, 1), (1, 0), (1, 3), (2, 3)}, -- 00111
    {(0, 1), (1, 3), (2, 2), (2, 3)}, -- 01011
    {(0, 1), (1, 0), (2, 2), (3, 2)}, -- 01101
    {(0, 1), (1, 3), (2, 3), (4, 1)}, -- 01110
    {(1, 0), (1, 3), (2, 3), (4, 0)}, -- 10110
    {(1, 0), (2, 2), (3, 2), (4, 0)}, -- 11100
    {(1, 3), (2, 2), (2, 3), (4, 0)}, -- 11010
    {(0, 1), (1, 3), (3, 2), (4, 1)}  -- 01200
  ] : Fin 8 → Finset (Incidence 5 4)) row

private def weight (row : Fin 8) : Weight 5 :=
  (![![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1], ![0, 1, 1, 0, 1], ![0, 1, 1, 1, 0],
     ![1, 0, 1, 1, 0], ![1, 1, 1, 0, 0], ![1, 1, 0, 1, 0], ![0, 1, 2, 0, 0]]
    : Fin 8 → Weight 5) row

private def tour (row : Fin 8) : List (Dart 5 4) :=
  tourOfLength witness (tree row) 24

private theorem trees_connected : ∀ row, ∀ u, u ∈ reachableVertices (tree row) (.inl 0) 8 := by
  decide +kernel

private theorem trees_card : ∀ row, (tree row).card = 8 := by decide +kernel

private theorem trees_span (row : Fin 8) : Spanning witness (tree row) := by
  refine ⟨Finset.sdiff_subset, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩⟩
  · exact connected_of_check (tree row) (.inl 0) 8 (trees_connected row)
  · rw [graph_edge_card, trees_card]
    simp [Vertex, Nat.card_eq_fintype_card]

private theorem weights_represented : ∀ row, Represents (tree row) (weight row) := by
  unfold Represents
  decide +kernel

private theorem selected_hypertree (row : Fin 8) : Hypertree witness (weight row) :=
  ⟨tree row, trees_span row, weights_represented row⟩

private theorem tours_valid : ∀ row, IsTour witness (tree row) (tour row) := by
  unfold IsTour
  decide +kernel

private theorem tours_emerald_first :
    ∀ row, EmeraldFirst (witness.incidences \ tree row) (tour row) := by
  unfold EmeraldFirst
  decide +kernel

private theorem selected_jaeger (row : Fin 8) : Jaeger witness (tree row) (tour row) :=
  ⟨trees_span row, tours_valid row, tours_emerald_first row⟩

private theorem no_four_cycle {m n : ℕ} {T : Finset (Incidence m n)} (hT : (graph T).IsTree)
    {e f : Fin m} {u v : Fin n} (hef : e ≠ f) (huv : u ≠ v)
    (heu : (e, u) ∈ T) (hfu : (f, u) ∈ T)
    (hev : (e, v) ∈ T) (hfv : (f, v) ∈ T) : False := by
  let p : (graph T).Walk (.inl e) (.inl f) :=
    SimpleGraph.Walk.cons (v := Sum.inr u) heu (.cons (v := Sum.inl f) hfu .nil)
  let q : (graph T).Walk (.inl e) (.inl f) :=
    SimpleGraph.Walk.cons (v := Sum.inr v) hev (.cons (v := Sum.inl f) hfv .nil)
  have hp : p.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    change ([Sum.inl e, Sum.inr u, Sum.inl f] : List (Vertex m n)).Nodup
    simp [hef]
  have hq : q.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    change ([Sum.inl e, Sum.inr v, Sum.inl f] : List (Vertex m n)).Nodup
    simp [hef]
  have heq := ExistsUnique.unique (hT.existsUnique_path (.inl e) (.inl f)) hp hq
  have hs := congrArg SimpleGraph.Walk.support heq
  change ([Sum.inl e, Sum.inr u, Sum.inl f] : List (Vertex m n)) =
    [Sum.inl e, Sum.inr v, Sum.inl f] at hs
  exact huv (by simpa using hs)

private theorem saturated {m n : ℕ} {G T : Finset (Incidence m n)} {e : Fin m}
    (hsub : T ⊆ G) (hdeg : degree T e = degree G e) {v : Fin n} (hv : (e, v) ∈ G) :
    (e, v) ∈ T := by
  have hf : T.filter (fun p => p.1 = e) = G.filter (fun p => p.1 = e) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hsub) hdeg.ge
  have hm : (e, v) ∈ G.filter (fun p => p.1 = e) := Finset.mem_filter.mpr ⟨hv, rfl⟩
  rw [← hf] at hm
  exact (Finset.mem_filter.mp hm).1

private theorem excludes_saturated_cycle (h : Weight 5) (e f : E) (u v : V)
    (check : e ≠ f ∧ u ≠ v ∧ (e, u) ∈ incidences ∧ (f, u) ∈ incidences ∧
      (e, v) ∈ incidences ∧ (f, v) ∈ incidences ∧
      h e + 1 = degree incidences e ∧ h f + 1 = degree incidences f) :
    ¬ Hypertree witness h := by
  obtain ⟨hef, huv, heu, hfu, hev, hfv, he, hf⟩ := check
  rintro ⟨T, ⟨hsub, hT⟩, hr⟩
  have hde : degree T e = degree incidences e := by exact_mod_cast (hr e).trans he
  have hdf : degree T f = degree incidences f := by exact_mod_cast (hr f).trans hf
  exact no_four_cycle hT hef huv (saturated hsub hde heu) (saturated hsub hdf hfu)
    (saturated hsub hde hev) (saturated hsub hdf hfv)

private theorem before_first {order : List E} {q : E} (first : order.head? = some q)
    (f : E) : ¬ Before order f q := by
  cases order with
  | nil => simp at first
  | cons e rest =>
    simp at first
    subst e
    simp [Before]

private theorem before_second {order : List E} {b q f : E}
    (nodup : order.Nodup) (first : order.head? = some b) (second : order[1]? = some q)
    (earlier : Before order f q) : f = b := by
  rcases order with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at first
  · simp at second
  simp at first second
  subst x y
  have hqb : q ≠ b := by
    intro he
    subst q
    simp at nodup
  by_cases hfb : f = b
  · exact hfb
  exfalso
  simp [Before, List.idxOf_cons_ne, hqb.symm, Ne.symm hfb] at earlier

private theorem transferred (row : Fin 8) (q earlier : E) (direction : Direction)
    (target : Fin 8) (check : ∀ e, exchange direction (weight row) q earlier e = weight target e) :
    Hypertree witness (exchange direction (weight row) q earlier) := by
  rw [funext check]
  exact selected_hypertree target

private theorem incompatible {orders : Weight 5 → List E} (agreement : Matches witness orders)
    (row : Fin 8) (q f : E) (direction : Direction)
    (earlier : Before (embeddingOrder (tour row)) f q)
    (transfers : Hypertree witness (exchange direction (weight row) q f))
    (chosen : q ∈ active witness direction (weight row) (orders (weight row))) : False := by
  obtain ⟨hi, he⟩ := agreement (tree row) (tour row) (weight row)
    (selected_jaeger row) (weights_represented row)
  have same : active witness direction (weight row) (orders (weight row)) =
      active witness direction (weight row) (embeddingOrder (tour row)) := by
    cases direction
    · exact hi
    · exact he
  rw [same] at chosen
  exact chosen f earlier transfers

private theorem forced_root {orders : Weight 5 → List E} (decision : DecisionOrders orders)
    (agreement : Matches witness orders) : decision.root = 1 := by
  let root := decision.root
  have activeAtRoot (direction : Direction) :
      root ∈ active witness direction (weight 0) (orders (weight 0)) :=
    fun f earlier => (before_first (decision.first (weight 0)) f earlier).elim
  change root = 1
  revert activeAtRoot
  generalize root = q
  intro hq
  fin_cases q
  · exact (incompatible agreement 0 0 4 .external (by decide +kernel)
      (transferred 0 0 4 .external 4 (by decide +kernel)) (hq .external)).elim
  · rfl
  · exact (incompatible agreement 0 2 1 .internal (by decide +kernel)
      (transferred 0 2 1 .internal 1 (by decide +kernel)) (hq .internal)).elim
  · exact (incompatible agreement 0 3 1 .internal (by decide +kernel)
      (transferred 0 3 1 .internal 2 (by decide +kernel)) (hq .internal)).elim
  · exact (incompatible agreement 0 4 1 .internal (by decide +kernel)
      (transferred 0 4 1 .internal 3 (by decide +kernel)) (hq .internal)).elim

private theorem impossible_child {orders : Weight 5 → List E} (decision : DecisionOrders orders)
    (agreement : Matches witness orders) : False := by
  have hb := forced_root decision agreement
  have length := (decision.permutation (weight 1)).length_eq
  simp at length
  let q := (orders (weight 1))[1]'(by omega)
  have hq : (orders (weight 1))[1]? = some q := by simp [q]
  have first (row : Fin 8) : (orders (weight row)).head? = some (1 : E) :=
    hb ▸ decision.first (weight row)
  have second (row : Fin 8) (value : weight row 1 = 1) :
      (orders (weight row))[1]? = some q := by
    have coord : weight row decision.root = weight 1 decision.root := by
      rw [hb, value]
      decide +kernel
    exact (decision.second (weight row) (weight 1) coord).trans hq
  have nodup (row : Fin 8) : (orders (weight row)).Nodup :=
    (decision.permutation (weight row)).nodup_iff.mpr (List.nodup_finRange 5)
  have secondActive (row : Fin 8) (direction : Direction) (value : weight row 1 = 1)
      (blocked : ¬ Hypertree witness (exchange direction (weight row) q 1)) :
      q ∈ active witness direction (weight row) (orders (weight row)) := by
    intro f earlier
    have hf := before_second (nodup row) (first row) (second row value) earlier
    simpa only [hf] using blocked
  revert hq secondActive
  generalize q = label
  intro hlabel hactive
  fin_cases label
  · apply incompatible agreement 2 0 4 .external (by decide +kernel)
      (transferred 2 0 4 .external 5 (by decide +kernel))
    apply hactive 2 .external (by decide +kernel)
    exact excludes_saturated_cycle _ 0 4 0 1 (by decide +kernel)
  · rcases ho : orders (weight 1) with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simpa [ho] using first (1 : Fin 8)
    · simp [ho] at hlabel
    · have hn := nodup (1 : Fin 8)
      simp [ho] at hn
      have hx := first (1 : Fin 8)
      simp [ho] at hx hlabel
      exact hn.1.1 (hx.trans hlabel.symm)
  · apply incompatible agreement 3 2 0 .internal (by decide +kernel)
      (transferred 3 2 0 .internal 6 (by decide +kernel))
    apply hactive 3 .internal (by decide +kernel)
    exact excludes_saturated_cycle _ 1 3 2 3 (by decide +kernel)
  · apply incompatible agreement 7 3 2 .external (by decide +kernel)
      (transferred 7 3 2 .external 3 (by decide +kernel))
    apply hactive 7 .external (by decide +kernel)
    exact excludes_saturated_cycle _ 2 3 2 3 (by decide +kernel)
  · apply incompatible agreement 1 4 0 .internal (by decide +kernel)
      (transferred 1 4 0 .internal 6 (by decide +kernel))
    apply hactive 1 .internal (by decide +kernel)
    exact excludes_saturated_cycle _ 1 3 2 3 (by decide +kernel)

/-- Problem 62 has a negative answer, already for five hyperedges and four vertices. -/
theorem result : ¬ claim := by
  intro universal
  obtain ⟨rank, tree, _, valid, agreement⟩ := universal 5 4 witness
  exact impossible_child (tree.necessary (by decide) valid) agreement

end D5.S0.Certificates.Combinatorics.TothmereszProblem62Refutation
