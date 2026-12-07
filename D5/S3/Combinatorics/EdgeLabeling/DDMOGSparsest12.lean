/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGSparsest12
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest12.connectedArcCounts12_isLeast; premises=D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount
   digest: The minimum arc count of a connected DDMOG on twelve vertices is 19. -/

import Std
import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Connected DDMOGs of order 12

The order-12 case of Question 1.15 of Aceska, Lort, Ripperger and Wilcher
(arXiv:2611.10196v1, p. 5). The degree bound reduces the exclusion of smaller
counts to the cubic case, where the labels give a finite system of additive
neighbor rows. A separate 19-arc certificate attains the minimum.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest12

open scoped BigOperators
open Finset AceskaLortRippergerSparsest14

namespace UnsignedRows

private def labels : List Nat := List.range' 1 12

private def choices (v : Nat) : List (List Nat) :=
  labels.flatMap fun x => labels.flatMap fun y =>
    let z := x + y
    if x < y && z ≤ 12 && x != v && y != v && z != v then [[x,y,z]] else []

private def rowMatch (completed : List (Nat × List Nat)) (v : Nat) (row : List Nat) : Bool :=
  completed.all fun (u, old) => (old.contains v) == (row.contains u)

private def search (todo : List (Nat × List (List Nat))) (completed : List (Nat × List Nat)) :
    List (List (Nat × List Nat)) :=
  match todo with
  | [] => [completed]
  | (v, candidates) :: tail =>
    (candidates.filter (rowMatch completed v)).flatMap fun row =>
      search tail ((v,row) :: completed)

private def graphs : List (List (Nat × List Nat)) := search (labels.map fun v => (v,choices v)) []

private def component (graph : List (Nat × List Nat)) : List Nat :=
  (List.range 11).foldl (fun seen _ => (seen ++
      (graph.filter fun p => seen.contains p.1).flatMap Prod.snd).eraseDups) [1]

/-- Check that the computed set contains 1, omits a label, and is closed under all rows. -/
private def closedProper (g : List (Nat × List Nat)) : Bool :=
  let seen := component g
  seen.contains 1 &&
    labels.any (fun v => !seen.contains v) &&
    g.all (fun (v, row) => !seen.contains v || row.all seen.contains)

private abbrev Row := List Nat
private abbrev Graph := List (Nat × Row)
private abbrev Pools := List (Nat × List Row)

-- Intersect each remaining row pool with the rows compatible with the new row.
private def restrict (completed : Graph) : Pools → Pools :=
  List.map fun (v, rows) => (v, rows.filter (rowMatch completed v))

private def restrictOne (entry : Nat × Row) : Pools → Pools :=
  List.map fun (v, rows) => (v, rows.filter fun row => (entry.2.contains v) == (row.contains entry.1))

private def hasEmptyPool (todo : Pools) : Bool :=
  todo.any fun (_, rows) => rows.isEmpty

-- The fuel is the number of remaining vertices. Filtering never removes a vertex.
private def searchForward : Nat → Pools → Graph → List Graph
  | _, [], completed => [completed]
  | 0, _ :: _, _ => []
  | fuel + 1, (v, rows) :: tail, completed =>
    bif hasEmptyPool ((v, rows) :: tail) then []
    else rows.flatMap fun row =>
      searchForward fuel (restrictOne (v, row) tail) ((v, row) :: completed)

private theorem filter_intersect (p q : Row → Bool) (rows : List Row) :
    (rows.filter q).filter p = rows.filter (fun row => p row && q row) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change (match q row with
      | true => row :: rows.filter q
      | false => rows.filter q).filter p =
      (match p row && q row with
      | true => row :: rows.filter (fun r => p r && q r)
      | false => rows.filter (fun r => p r && q r))
    cases hq : q row with
    | false =>
      cases p row <;> exact ih
    | true =>
      change (match p row with
        | true => row :: (rows.filter q).filter p
        | false => (rows.filter q).filter p) = _
      cases p row
      · exact ih
      · exact congrArg (List.cons row) ih

private theorem restrict_cons (entry : Nat × Row) (done : Graph) (todo : Pools) :
    restrictOne entry (restrict done todo) = restrict (entry :: done) todo := by
  induction todo with
  | nil => rfl
  | cons pool tail ih =>
    obtain ⟨v, rows⟩ := pool
    obtain ⟨u, old⟩ := entry
    change (v, (rows.filter (rowMatch done v)).filter ((fun row => (old.contains v) == (row.contains u)))) ::
      restrictOne (u, old) (restrict done tail) =
      (v, rows.filter (rowMatch ((u, old) :: done) v)) ::
        restrict ((u, old) :: done) tail
    rw [ih, filter_intersect]
    unfold rowMatch
    rfl

private theorem flatMap_eq_of_pointwise {α β : Type} (rows : List α) {f g : α → List β}
    (h : ∀ row, f row = g row) : rows.flatMap f = rows.flatMap g := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    change f row ++ tail.flatMap f = g row ++ tail.flatMap g
    rw [h row, ih]

private theorem flatMap_nil_of_pointwise (rows : List Row) (f : Row → List Graph)
    (h : ∀ row, f row = []) : rows.flatMap f = [] := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    change f row ++ tail.flatMap f = []
    rw [h row, ih]
    rfl

private theorem restrictOne_hasEmptyPool (entry : Nat × Row) (todo : Pools)
    (h : hasEmptyPool todo = true) : hasEmptyPool (restrictOne entry todo) = true := by
  induction todo with
  | nil => cases h
  | cons pool rest ih =>
    obtain ⟨u, candidates⟩ := pool
    cases candidates with
    | nil => rfl
    | cons a as =>
      change hasEmptyPool rest = true at h
      change (((a :: as).filter (fun row => entry.2.contains u == row.contains entry.1)).isEmpty ||
        hasEmptyPool (restrictOne entry rest)) = true
      rw [ih h]
      cases ((a :: as).filter (fun row => entry.2.contains u == row.contains entry.1)).isEmpty <;> rfl

-- An empty pool in the restricted state excludes every completion of the prefix.
private theorem search_eq_nil_of_empty (todo : Pools) (done : Graph)
    (h : hasEmptyPool (restrict done todo) = true) : search todo done = [] := by
  induction todo generalizing done with
  | nil => cases h
  | cons pool tail ih =>
    obtain ⟨v, rows⟩ := pool
    change ((rows.filter (rowMatch done v)).isEmpty ||
      hasEmptyPool (restrict done tail)) = true at h
    change (rows.filter (rowMatch done v)).flatMap
      (fun row => search tail ((v, row) :: done)) = []
    generalize hrows : rows.filter (rowMatch done v) = filtered at h ⊢
    cases filtered with
    | nil => rfl
    | cons row filtered =>
      change hasEmptyPool (restrict done tail) = true at h
      apply flatMap_nil_of_pointwise
      intro next
      apply ih
      rw [← restrict_cons]
      exact restrictOne_hasEmptyPool (v, next) _ h

private theorem searchForward_eq (fuel : Nat) (todo : Pools) (done : Graph)
    (h : fuel = todo.length) : searchForward fuel (restrict done todo) done = search todo done := by
  induction fuel generalizing todo done with
  | zero =>
    cases todo with
    | nil => rfl
    | cons pool tail => cases h
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons pool tail =>
      obtain ⟨v, rows⟩ := pool
      change fuel + 1 = tail.length + 1 at h
      have htail := Nat.succ.inj h
      show (bif hasEmptyPool (restrict done ((v, rows) :: tail)) then []
        else (rows.filter (rowMatch done v)).flatMap fun row =>
          searchForward fuel (restrictOne (v, row) (restrict done tail)) ((v, row) :: done)) =
        (rows.filter (rowMatch done v)).flatMap fun row => search tail ((v, row) :: done)
      cases he : hasEmptyPool (restrict done ((v, rows) :: tail)) with
      | false =>
        apply flatMap_eq_of_pointwise
        intro row
        rw [restrict_cons]
        exact ih tail ((v, row) :: done) htail
      | true =>
        exact (search_eq_nil_of_empty ((v, rows) :: tail) done he).symm

private theorem restrict_nil (todo : Pools) : restrict [] todo = todo := by
  have filter_true (rows : List Row) : rows.filter (fun _ => true) = rows := by
    induction rows with
    | nil => rfl
    | cons row tail ih => exact congrArg (List.cons row) ih
  induction todo with
  | nil => rfl
  | cons pool tail ih =>
    obtain ⟨v, rows⟩ := pool
    change (v, rows.filter (fun _ => true)) :: restrict [] tail = (v, rows) :: tail
    rw [filter_true, ih]

private def pools : Pools := labels.map fun v => (v, choices v)

private theorem graphs_eq_searchForward : graphs = searchForward 12 pools [] := by
  have h := searchForward_eq 12 pools [] (by rfl)
  rw [restrict_nil] at h
  exact h.symm

-- All branches fix the row of vertex 1 before checking the remaining eleven vertices.
private def branchGraphs (rows : List Row) : List Graph :=
  rows.flatMap fun row => searchForward 11 (restrictOne (1, row) pools.tail) [(1, row)]

private theorem searchForward_first : searchForward 12 pools [] = branchGraphs (choices 1) := by
  have allPoolsNonempty : hasEmptyPool ((1, choices 1) :: pools.tail) = false := by decide +kernel
  change (bif hasEmptyPool ((1, choices 1) :: pools.tail) then []
    else branchGraphs (choices 1)) = branchGraphs (choices 1)
  have branch_of_false (empty : Bool) (gs : List Graph) (h : empty = false) :
      (bif empty then [] else gs) = gs := by
    cases h
    rfl
  exact branch_of_false _ (branchGraphs (choices 1)) allPoolsNonempty

private def firstRows (start : Nat) : List Row := ((choices 1).drop start).take 4

private theorem firstRows_cover :
    choices 1 = firstRows 0 ++ firstRows 4 ++ firstRows 8 ++ firstRows 12 ++ firstRows 16 := by
  decide +kernel

private theorem branchGraphs_append (xs ys : List Row) :
    branchGraphs (xs ++ ys) = branchGraphs xs ++ branchGraphs ys := by
  have append_assoc {α : Type} (xs ys zs : List α) :
      (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  let f := fun row => searchForward 11 (restrictOne (1, row) pools.tail) [(1, row)]
  change (xs ++ ys).flatMap f = xs.flatMap f ++ ys.flatMap f
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x ++ (xs ++ ys).flatMap f = (f x ++ xs.flatMap f) ++ ys.flatMap f
    rw [ih, append_assoc]

private abbrev Certified (gs : List Graph) (n : Nat) :=
  gs.length = n ∧ gs.all closedProper = true

private theorem certified_append {xs ys : List Graph} {m n : Nat}
    (hx : Certified xs m) (hy : Certified ys n) : Certified (xs ++ ys) (n + m) := by
  have length_append (xs ys : List Graph) : (xs ++ ys).length = ys.length + xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg Nat.succ ih
  have all_append (p : Graph → Bool) (xs ys : List Graph) (h : xs.all p = true)
      (k : ys.all p = true) : (xs ++ ys).all p = true := by
    induction xs with
    | nil => exact k
    | cons x xs ih =>
      change (p x && xs.all p) = true at h
      change (p x && (xs ++ ys).all p) = true
      cases hpx : p x with
      | false =>
        rw [hpx] at h
        cases h
      | true =>
        rw [hpx] at h
        exact ih h
  refine ⟨?_, all_append closedProper xs ys hx.2 hy.2⟩
  have hlen := length_append xs ys
  rw [hy.1, hx.1] at hlen
  exact hlen

private theorem certified_branches_append (xs ys : List Row) (m n : Nat)
    (hx : Certified (branchGraphs xs) m) (hy : Certified (branchGraphs ys) n) :
    Certified (branchGraphs (xs ++ ys)) (n + m) := by
  rw [branchGraphs_append xs ys]
  exact @certified_append (branchGraphs xs) (branchGraphs ys) m n hx hy

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem firstRows_0_certified : Certified (branchGraphs (firstRows 0)) 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem firstRows_4_certified : Certified (branchGraphs (firstRows 4)) 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem firstRows_8_certified : Certified (branchGraphs (firstRows 8)) 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem firstRows_12_certified : Certified (branchGraphs (firstRows 12)) 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem firstRows_16_certified : Certified (branchGraphs (firstRows 16)) 5 := by
  decide +kernel

private theorem searchForward_certificate : Certified (searchForward 12 pools []) 24 := by
  rw [searchForward_first, firstRows_cover]
  exact certified_branches_append (firstRows 0) (firstRows 4 ++ firstRows 8 ++ firstRows 12 ++ firstRows 16) 3 21 firstRows_0_certified
    (certified_branches_append (firstRows 4) (firstRows 8 ++ firstRows 12 ++ firstRows 16) 5 16 firstRows_4_certified
      (certified_branches_append (firstRows 8) (firstRows 12 ++ firstRows 16) 5 11 firstRows_8_certified
        (certified_branches_append (firstRows 12) (firstRows 16) 6 5
          firstRows_12_certified firstRows_16_certified)))

private theorem enum_certificate : graphs.length = 24 ∧ graphs.all closedProper = true :=
  graphs_eq_searchForward ▸ searchForward_certificate

private theorem mem_labels {v : Nat} : v ∈ labels ↔ 1 ≤ v ∧ v ≤ 12 := by
  simp only [labels, List.mem_range'_1]
  omega

private theorem triple_mem_choices {v x y : Nat} (hx : x ∈ labels) (hy : y ∈ labels)
    (hlt : x < y) (hsum : x + y ≤ 12)
    (hxv : x ≠ v) (hyv : y ≠ v) (hzv : x + y ≠ v) :
    [x, y, x + y] ∈ choices v := by
  unfold choices
  apply List.mem_flatMap.mpr
  refine ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
  simp [hlt, hsum, hxv, hyv, hzv]

/-- The recursive search keeps every choice of legal rows with symmetric membership. -/
private theorem search_complete (row : Nat → List Nat)
    (hrow : ∀ v ∈ labels, row v ∈ choices v)
    (hsym : ∀ u ∈ labels, ∀ v ∈ labels, (row u).contains v = (row v).contains u) :
    (labels.reverse.map fun v => (v, row v)) ∈ graphs := by
  let entry := fun v => (v, row v)
  have aux (todo done : List Nat) (htodo : ∀ v ∈ todo, v ∈ labels)
      (hdone : ∀ v ∈ done, v ∈ labels) :
      ((todo.reverse ++ done).map entry) ∈
        search (todo.map fun v => (v, choices v)) (done.map entry) := by
    induction todo generalizing done with
    | nil => simp [search]
    | cons v todo ih =>
      have hv := htodo v (by simp)
      rw [List.map_cons, search]
      apply List.mem_flatMap.mpr
      refine ⟨row v, List.mem_filter.mpr ⟨hrow v hv, ?_⟩, ?_⟩
      · apply List.all_eq_true.mpr
        intro pair hp
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
        change ((row u).contains v == (row v).contains u) = true
        rw [hsym u (hdone u hu) v hv]
        simp
      · have htail : ∀ u ∈ todo, u ∈ labels :=
          fun u hu => htodo u (List.mem_cons_of_mem _ hu)
        have hnext : ∀ u ∈ v :: done, u ∈ labels := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hv
          · exact hdone u hu
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons]
          using ih (v :: done) htail hnext
  simpa only [graphs, entry, List.append_nil, List.map_nil]
    using aux labels [] (fun _ h => h) (by simp)

private theorem exists_proper_closed_set {g : List (Nat × List Nat)} (hg : g ∈ graphs) :
    ∃ seen : List Nat, 1 ∈ seen ∧ (∃ w ∈ labels, w ∉ seen) ∧
      ∀ v row, (v, row) ∈ g → v ∈ seen → ∀ w ∈ row, w ∈ seen := by
  have h := List.all_eq_true.mp enum_certificate.2 g hg
  simp only [closedProper, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.not_eq_true', List.contains_iff_mem] at h
  obtain ⟨⟨hone, w, hw, hout⟩, hclosed⟩ := h
  have hout' : w ∉ component g := by
    intro h
    have htrue : (component g).contains w = true := List.contains_iff_mem.mpr h
    exact Bool.false_ne_true (hout.symm.trans htrue)
  refine ⟨component g, hone, ⟨w, hw, hout'⟩, ?_⟩
  intro v row hp hv u hu
  have hrow := hclosed (v, row) hp
  have hseen : (component g).contains v = true := List.contains_iff_mem.mpr hv
  simp only [hseen, Bool.not_true, Bool.false_or] at hrow
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hrow u hu)

end UnsignedRows

namespace Certificate

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def arcs : Finset (Fin 12 × Fin 12) :=
  {(1,0), (1,10), (10,9), (7,10), (9,2), (9,7), (0,2), (0,7), (2,4), (2,5), (3,4), (3,6), (4,6), (5,11), (6,8), (8,0), (8,5), (11,1), (11,3)}

private def witness : Digraph (Fin 12) := ⟨fun u v => (u,v) ∈ arcs⟩

private def labels (v : Fin 12) : ℤ := (v.val : ℤ) + 1

private instance witness_adj_decidable : DecidableRel witness.Adj :=
  inferInstanceAs (DecidableRel (fun u v : Fin 12 => (u,v) ∈ arcs))

private instance underlying_adj_decidable : DecidableRel witness.toSimpleGraphInclusive.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel witness.Adj).Adj)

private theorem witness_oriented : Std.Asymm witness.Adj := by
  apply asymm_def.mpr
  decide +kernel

private theorem labels_consecutive : IsConsecutiveLabeling labels := by
  let shift : ℕ ↪ ℤ := Nat.castEmbedding.trans (addLeftEmbedding 1)
  let shiftedFin : Fin 12 ↪ ℤ := Fin.valEmbedding.trans shift
  have image_eq : shiftedFin '' Set.univ = Set.Icc (1 : ℤ) (↑(12 : ℕ)) := by
    rw [← Finset.coe_univ, ← Finset.coe_map, ← Finset.coe_Icc,
      show shiftedFin = Fin.valEmbedding.trans shift from rfl, ← Finset.map_map,
      Fin.map_valEmbedding_univ, Nat.Iio_eq_range, Int.Icc_eq_finset_map,
      add_sub_cancel_right, Int.toNat_natCast]
  have labels_eq : (shiftedFin : Fin 12 → ℤ) = labels := by
    funext v
    change (1 : ℤ) + (v.val : ℤ) = (v.val : ℤ) + 1
    exact add_comm _ _
  have bijective := shiftedFin.injective.bijOn_image (s := Set.univ)
  rw [image_eq, labels_eq] at bijective
  simpa only [IsConsecutiveLabeling, Fintype.card_fin] using bijective

private def computableWeight (x : Fin 12) : ℤ :=
  (∑ y : Fin 12, if (y, x) ∈ arcs then labels y else 0) -
    (∑ y : Fin 12, if (x, y) ∈ arcs then labels y else 0)

private theorem witness_weights : ∀ x : Fin 12, weight witness labels x = 0 := by
  have hcomputed : ∀ x : Fin 12, computableWeight x = 0 := by decide +kernel
  intro x
  suffices weight witness labels x = computableWeight x from this.trans (hcomputed x)
  classical
  simp only [weight, computableWeight, Set.mem_ofPred_eq, witness]
  congr 1
  · apply Finset.sum_congr rfl
    intro y _
    by_cases h : (y, x) ∈ arcs <;> simp [h]
  · apply Finset.sum_congr rfl
    intro y _
    by_cases h : (x, y) ∈ arcs <;> simp [h]

private theorem witness_ddm : IsDDMLabeling witness labels := by
  exact ⟨labels_consecutive, 0, witness_weights⟩

private theorem witness_edges : edgeCount witness = 19 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  decide +kernel

private theorem witness_connected : witness.toSimpleGraphInclusive.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, ?_⟩
  have h0 : witness.toSimpleGraphInclusive.Reachable 0 0 := SimpleGraph.Reachable.refl _
  have h1 : witness.toSimpleGraphInclusive.Reachable 0 1 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 1 from by decide +kernel).reachable
  have h2 : witness.toSimpleGraphInclusive.Reachable 0 2 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 2 from by decide +kernel).reachable
  have h7 : witness.toSimpleGraphInclusive.Reachable 0 7 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 7 from by decide +kernel).reachable
  have h8 : witness.toSimpleGraphInclusive.Reachable 0 8 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 8 from by decide +kernel).reachable
  have h10 : witness.toSimpleGraphInclusive.Reachable 0 10 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 10 from by decide +kernel).reachable
  have h11 : witness.toSimpleGraphInclusive.Reachable 0 11 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 11 from by decide +kernel).reachable
  have h9 : witness.toSimpleGraphInclusive.Reachable 0 9 :=
    h2.trans (show witness.toSimpleGraphInclusive.Adj 2 9 from by decide +kernel).reachable
  have h4 : witness.toSimpleGraphInclusive.Reachable 0 4 :=
    h2.trans (show witness.toSimpleGraphInclusive.Adj 2 4 from by decide +kernel).reachable
  have h5 : witness.toSimpleGraphInclusive.Reachable 0 5 :=
    h2.trans (show witness.toSimpleGraphInclusive.Adj 2 5 from by decide +kernel).reachable
  have h6 : witness.toSimpleGraphInclusive.Reachable 0 6 :=
    h8.trans (show witness.toSimpleGraphInclusive.Adj 8 6 from by decide +kernel).reachable
  have h3 : witness.toSimpleGraphInclusive.Reachable 0 3 :=
    h11.trans (show witness.toSimpleGraphInclusive.Adj 11 3 from by decide +kernel).reachable
  intro v
  fin_cases v <;> assumption

end Certificate

open UnsignedRows

variable {V : Type} [Fintype V]

open Classical in
/-- A balanced nonisolated vertex splits its neighbors into two nonempty disjoint
sets with equal label sums. -/
private theorem neighbor_partition {D : Digraph V} {f : V → ℤ}
    (hasymm : Std.Asymm D.Adj) (hpos : ∀ v, 0 < f v)
    (v : V) (hdegree : 0 < D.toSimpleGraphInclusive.degree v)
    (hzero : weight D f v = 0) :
    ∃ incoming outgoing : Finset V,
      Disjoint incoming outgoing ∧ incoming.Nonempty ∧ outgoing.Nonempty ∧
        D.toSimpleGraphInclusive.neighborFinset v = incoming ∪ outgoing ∧
        (∑ u ∈ incoming, f u) = ∑ u ∈ outgoing, f u := by
  let incoming := univ.filter fun u => D.Adj u v
  let outgoing := univ.filter fun u => D.Adj v u
  have hdisj : Disjoint incoming outgoing := by
    refine disjoint_left.mpr fun u hi ho => ?_
    exact (asymm_def.mp hasymm (mem_filter.mp hi).2) (mem_filter.mp ho).2
  have hneighbors : D.toSimpleGraphInclusive.neighborFinset v = incoming ∪ outgoing := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, mem_union, incoming, outgoing, mem_filter,
      mem_univ, true_and, DDMOGSparsest24.underlying_adj_iff hasymm, or_comm]
  have hbalance : (∑ u ∈ incoming, f u) = ∑ u ∈ outgoing, f u := by
    simpa only [weight, Set.mem_ofPred_eq, incoming, outgoing, sum_filter, sub_eq_zero]
      using hzero
  have sum_pos_iff (s : Finset V) : (0 < ∑ u ∈ s, f u) ↔ s.Nonempty := by
    refine ⟨fun h => ?_, fun hn => sum_pos (fun u _ => hpos u) hn⟩
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at h
  have hiff : incoming.Nonempty ↔ outgoing.Nonempty := by
    rw [← sum_pos_iff incoming, ← sum_pos_iff outgoing, hbalance]
  have hsome : (incoming ∪ outgoing).Nonempty := by
    rw [← hneighbors, ← card_pos]
    exact hdegree
  have hi : incoming.Nonempty := by
    rcases union_nonempty.mp hsome with hi | ho
    · exact hi
    · exact hiff.mpr ho
  exact ⟨incoming, outgoing, hdisj, hi, hiff.mp hi, hneighbors, hbalance⟩

open Classical in
/-- A cubic balanced vertex has two neighbors whose labels add to the third. -/
private theorem cubic_neighbors {D : Digraph V} {f : V → ℤ}
    (hasymm : Std.Asymm D.Adj) (hpos : ∀ v, 0 < f v) (hinj : Function.Injective f)
    (v : V) (hdegree : D.toSimpleGraphInclusive.degree v = 3)
    (hzero : weight D f v = 0) :
    ∃ a b c, f a < f b ∧ f c = f a + f b ∧
      ∀ u, D.toSimpleGraphInclusive.Adj v u ↔ u = a ∨ u = b ∨ u = c := by
  obtain ⟨incoming, outgoing, hdisj, hi, ho, hneighbors, hbalance⟩ :=
    neighbor_partition hasymm hpos v (by omega) hzero
  have hcard : incoming.card + outgoing.card = 3 := by
    rwa [SimpleGraph.degree, hneighbors, card_union_of_disjoint hdisj] at hdegree
  have hi := card_pos.mpr hi
  have ho := card_pos.mpr ho
  obtain ⟨pair, single, hpair, hsingle, hunion, hsum⟩ :
      ∃ pair single : Finset V, pair.card = 2 ∧ single.card = 1 ∧
        D.toSimpleGraphInclusive.neighborFinset v = pair ∪ single ∧
        (∑ u ∈ pair, f u) = ∑ u ∈ single, f u := by
    by_cases h : incoming.card = 2
    · exact ⟨incoming, outgoing, h, by omega, hneighbors, hbalance⟩
    · exact ⟨outgoing, incoming, by omega, by omega,
        hneighbors.trans (union_comm _ _), hbalance.symm⟩
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hpair
  obtain ⟨c, rfl⟩ := card_eq_one.mp hsingle
  have hsum' : f c = f a + f b := by
    simpa [sum_insert, hab] using hsum.symm
  have hadj (u : V) : D.toSimpleGraphInclusive.Adj v u ↔ u = a ∨ u = b ∨ u = c := by
    rw [← SimpleGraph.mem_neighborFinset, hunion]
    simp
  rcases lt_or_gt_of_ne (fun h => hab (hinj h)) with h | h
  · exact ⟨a, b, c, h, hsum', hadj⟩
  · exact ⟨b, a, c, h, by simpa [add_comm] using hsum',
      fun u => by simpa only [or_left_comm] using hadj u⟩

private theorem consecutive_toNat {f : V → ℤ} (hcard : Fintype.card V = 12)
    (hf : IsConsecutiveLabeling f) :
    (∀ v, 0 < f v) ∧ Function.Injective (fun v => (f v).toNat) ∧
      (∀ v, (f v).toNat ∈ labels) ∧ (∀ n ∈ labels, ∃ v, (f v).toNat = n) := by
  have hrange (v : V) : (1 : ℤ) ≤ f v ∧ f v ≤ 12 := by
    simpa [hcard] using hf.mapsTo (Set.mem_univ v)
  have hpos (v : V) : 0 < f v := by have := (hrange v).1; omega
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro u v huv
    apply hf.injOn (Set.mem_univ u) (Set.mem_univ v)
    have := hpos u
    have := hpos v
    dsimp only at huv
    omega
  · intro v
    rw [mem_labels]
    have := hrange v
    omega
  · intro n hn
    obtain ⟨hmin, hmax⟩ := mem_labels.mp hn
    have hn' : (n : ℤ) ∈ Set.Icc (1 : ℤ) (Fintype.card V : ℤ) := by
      rw [Set.mem_Icc, hcard]
      omega
    obtain ⟨v, -, hv⟩ := hf.surjOn hn'
    exact ⟨v, by simp [hv]⟩

open Classical in
/-- Every cubic DDMOG with 12 vertices appears in the unsigned row enumeration
after replacing vertices by their consecutive labels. -/
private theorem cubic_ddmog_yields_unsigned_rows {D : Digraph V} {f : V → ℤ}
    (hcard : Fintype.card V = 12) (hasymm : Std.Asymm D.Adj) (hlabel : IsDDMLabeling D f)
    (hcubic : D.toSimpleGraphInclusive.IsRegularOfDegree 3) :
    ∃ g ∈ graphs, ∀ u : V, ∃ row : List Nat, ((f u).toNat, row) ∈ g ∧
      ∀ v : V, D.toSimpleGraphInclusive.Adj u v ↔ (f v).toNat ∈ row := by
  let label := fun v => (f v).toNat
  obtain ⟨hpos, hinjNat, hmem, hsurj⟩ := consecutive_toNat hcard hlabel.1
  have hinj : Function.Injective f := fun _ _ h => hinjNat (congrArg Int.toNat h)
  have hvalid (u : V) : ∃ row ∈ choices (label u),
      ∀ v : V, D.toSimpleGraphInclusive.Adj u v ↔ label v ∈ row := by
    obtain ⟨a, b, c, hlt, hsum, hadj⟩ :=
      cubic_neighbors hasymm hpos hinj u (hcubic u) (DDMOGSparsest24.weight_eq_zero hlabel u)
    have hlt' : label a < label b := by
      have := hpos a
      have := hpos b
      dsimp only [label]
      omega
    have hsum' : label c = label a + label b := by
      have := hpos a
      have := hpos b
      dsimp only [label]
      omega
    have hne (v : V) (hv : D.toSimpleGraphInclusive.Adj u v) : label v ≠ label u := by
      intro h
      have huv : v = u := hinjNat h
      subst v
      exact D.toSimpleGraphInclusive.loopless.irrefl u hv
    have ha := hne a ((hadj a).mpr (Or.inl rfl))
    have hb := hne b ((hadj b).mpr (Or.inr (Or.inl rfl)))
    have hc := hne c ((hadj c).mpr (Or.inr (Or.inr rfl)))
    have hmax := (mem_labels.mp (hmem c)).2
    change label c ≤ 12 at hmax
    rw [hsum'] at hc hmax
    refine ⟨[label a, label b, label a + label b],
      triple_mem_choices (hmem a) (hmem b) hlt' hmax ha hb hc, ?_⟩
    intro v
    rw [← hsum', hadj]
    simp [hinjNat.eq_iff, label]
  have hall (n : Nat) : ∃ row : List Nat, n ∈ labels → row ∈ choices n ∧
      ∀ u : V, label u = n → ∀ v : V, D.toSimpleGraphInclusive.Adj u v ↔ label v ∈ row := by
    by_cases hn : n ∈ labels
    · obtain ⟨u, hu⟩ := hsurj n hn
      obtain ⟨row, hrow, hmatch⟩ := hvalid u
      refine ⟨row, fun _ => ⟨hu ▸ hrow, ?_⟩⟩
      intro w hw
      have : w = u := hinjNat (hw.trans hu.symm)
      subst w
      exact hmatch
    · exact ⟨[], fun h => (hn h).elim⟩
  choose row hrow using hall
  have hmatch (u v : V) :
      D.toSimpleGraphInclusive.Adj u v ↔ label v ∈ row (label u) :=
    (hrow (label u) (hmem u)).2 u rfl v
  have hsym (n : Nat) (hn : n ∈ labels) (m : Nat) (hm : m ∈ labels) :
      (row n).contains m = (row m).contains n := by
    obtain ⟨u, hu⟩ := hsurj n hn
    obtain ⟨v, hv⟩ := hsurj m hm
    rw [← hu, ← hv]
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem, List.contains_iff_mem, ← hmatch u v, ← hmatch v u]
    exact D.toSimpleGraphInclusive.adj_comm u v
  let g := labels.reverse.map fun n => (n, row n)
  refine ⟨g, search_complete row (fun n hn => (hrow n hn).1) hsym, ?_⟩
  intro u
  refine ⟨row (label u), ?_, hmatch u⟩
  exact List.mem_map.mpr ⟨label u, List.mem_reverse.mpr (hmem u), rfl⟩

open Classical in
private theorem eighteen_arcs_yields_unsigned_rows {D : Digraph V} {f : V → ℤ}
    (hcard : Fintype.card V = 12) (hasymm : Std.Asymm D.Adj)
    (hconn : D.toSimpleGraphInclusive.Connected) (hlabel : IsDDMLabeling D f)
    (hcount : edgeCount D = 18) :
    ∃ g ∈ graphs, ∀ u : V, ∃ row : List Nat, ((f u).toNat, row) ∈ g ∧
      ∀ v : V, D.toSimpleGraphInclusive.Adj u v ↔ (f v).toNat ∈ row := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdegree (v : V) := hconn.preconnected.degree_pos_of_nontrivial v
  have hcubic := (DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount D f hasymm hlabel hdegree).2.mp
    (by simp [hcard, hcount])
  exact cubic_ddmog_yields_unsigned_rows hcard hasymm hlabel hcubic

omit [Fintype V] in
/-- A graph walk stays in every adjacency-closed set that contains its start. -/
private theorem walk_stays_in {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u v, G.Adj u v → u ∈ S → v ∈ S) {u v : V}
    (p : G.Walk u v) (hu : u ∈ S) : v ∈ S := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ _ hadj hu)

open Classical in
/-- Every connected DDMOG on an arbitrary 12-element vertex type has at least 19 arcs. -/
private theorem nineteen_le_edgeCount {D : Digraph V} {f : V → ℤ}
    (hcard : Fintype.card V = 12) (hasymm : Std.Asymm D.Adj)
    (hconn : D.toSimpleGraphInclusive.Connected) (hlabel : IsDDMLabeling D f) :
    19 ≤ edgeCount D := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdegree (v : V) := hconn.preconnected.degree_pos_of_nontrivial v
  have hlower := (DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount D f hasymm hlabel hdegree).1
  by_contra h
  have hcount : edgeCount D = 18 := by omega
  obtain ⟨g, hg, hrows⟩ :=
    eighteen_arcs_yields_unsigned_rows hcard hasymm hconn hlabel hcount
  obtain ⟨seen, hone, ⟨n, hn, hnout⟩, hclosed⟩ := exists_proper_closed_set hg
  obtain ⟨_, _, _, hsurj⟩ := consecutive_toNat hcard hlabel.1
  have h1 : 1 ∈ labels := mem_labels.mpr (by omega)
  obtain ⟨a, ha⟩ := hsurj 1 h1
  obtain ⟨b, hb⟩ := hsurj n hn
  let S : Set V := {v | (f v).toNat ∈ seen}
  have hstep (u v : V) (huv : D.toSimpleGraphInclusive.Adj u v) (hu : u ∈ S) : v ∈ S := by
    obtain ⟨row, hrow, hadj⟩ := hrows u
    exact hclosed _ row hrow hu _ ((hadj v).mp huv)
  obtain ⟨p⟩ := hconn a b
  have hastart : a ∈ S := by simpa [S, ha] using hone
  have hfinish := walk_stays_in hstep p hastart
  exact hnout (by simpa [S, hb] using hfinish)

/-- The minimum arc count of a connected DDMOG of order 12 is 19. -/
theorem connectedArcCounts12_isLeast :
    let count := fun D : Digraph (Fin 12) => edgeCount D
    IsLeast {m : ℕ | ∃ (D : Digraph (Fin 12)) (f : Fin 12 → ℤ),
      Std.Asymm D.Adj ∧ D.toSimpleGraphInclusive.Connected ∧
        IsDDMLabeling D f ∧ count D = m} 19 := by
  dsimp only
  constructor
  · exact ⟨Certificate.witness, Certificate.labels, Certificate.witness_oriented,
      Certificate.witness_connected, Certificate.witness_ddm, Certificate.witness_edges⟩
  · rintro m ⟨D, f, hasymm, hconn, hlabel, rfl⟩
    exact nineteen_le_edgeCount (Fintype.card_fin 12) hasymm hconn hlabel

end D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest12
