/- GID: D5/S3/Combinatorics/Graph/Distances/SpliceAdjacencyTable
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/SpliceAdjacencyTable
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Capped factor rows encode the adjacency table after identifying all roots. -/

module

public import D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
public import Mathlib.Data.Fintype.BigOperators

/-!
# Adjacency tables of splices

The splice identifies the specified roots of a heterogeneous family, extending
the two-factor operation of arXiv:2101.10012v2, §2.2. The table constraints
are Definition 3.1 of arXiv:2612.29991v1.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable

open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
open D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
  (Row cap minimum targets pairs localExternal signature rowCost Feasible adjacencyEntry
    rootType externalDistance)

variable {I : Type*} {V : I → Type*} (H : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)

/-- The common root is represented by `none`. -/
abbrev Vertex := Option (Σ i, {v : V i // v ≠ r i})

variable [DecidableEq I]

def spliceAdj : Vertex r → Vertex r → Prop
  | none, none => False
  | none, some ⟨i, x⟩ => (H i).Adj (r i) x
  | some ⟨i, x⟩, none => (H i).Adj x (r i)
  | some ⟨i, x⟩, some ⟨j, y⟩ =>
    if h : i = j then (H j).Adj (cast (congrArg V h) x.val) y.val else False

/-- All and only the factor edges survive the root identification. -/
def splice : SimpleGraph (Vertex r) where
  Adj := spliceAdj H r
  symm := ⟨by
    intro x y
    cases x with
    | none =>
      cases y with
      | none => simp [spliceAdj]
      | some y => exact (H y.1).adj_symm
    | some x =>
      cases y with
      | none => exact (H x.1).adj_symm
      | some y =>
        obtain ⟨i, x⟩ := x
        obtain ⟨j, y⟩ := y
        by_cases h : i = j
        · subst j
          simpa [spliceAdj] using (H i).adj_symm (u := x.val) (v := y.val)
        · simp [spliceAdj, h, Ne.symm h]⟩
  loopless := ⟨by
    intro x
    cases x with
    | none => simp [spliceAdj]
    | some x => obtain ⟨i, x⟩ := x; simp [spliceAdj]⟩

variable [∀ i, DecidableEq (V i)] [∀ i, DecidableRel (H i).Adj]

instance spliceDecidableRel : DecidableRel (splice H r).Adj := by
  intro x y
  unfold splice
  cases x with
  | none =>
    cases y with
    | none => exact isFalse id
    | some y => obtain ⟨j, y⟩ := y; exact inferInstanceAs (Decidable ((H j).Adj (r j) y))
  | some x =>
    obtain ⟨i, x⟩ := x
    cases y with
    | none => exact inferInstanceAs (Decidable ((H i).Adj x (r i)))
    | some y =>
      obtain ⟨j, y⟩ := y
      exact inferInstanceAs (Decidable
        (if h : i = j then (H j).Adj (cast (congrArg V h) x.val) y.val else False))

/-- The inclusion of a factor sends its root to the common root. -/
def vertex (i : I) (x : V i) : Vertex r :=
  if h : x = r i then none else some ⟨i, ⟨x, h⟩⟩

omit [DecidableEq I] in
@[simp] private theorem vertex_root (i : I) : vertex r i (r i) = none := by
  simp [vertex]

omit [DecidableEq I] in
@[simp] private theorem vertex_nonroot (i : I) (x : {v : V i // v ≠ r i}) :
    vertex r i x.val = some ⟨i, x⟩ := by
  simp [vertex, x.property]

omit [DecidableEq I] in
private theorem vertex_injective (i : I) : Function.Injective (vertex r i) := by
  intro x y h
  by_cases hx : x = r i <;> by_cases hy : y = r i <;>
    simp_all [vertex]

omit [∀ i, DecidableRel (H i).Adj] in
@[simp] private theorem local_adj (i : I) (x y : V i) :
    (splice H r).Adj (vertex r i x) (vertex r i y) ↔ (H i).Adj x y := by
  by_cases hx : x = r i <;> by_cases hy : y = r i <;>
    simp_all [vertex, splice, spliceAdj]

@[simp] private theorem local_distance (i : I) (x y : V i) :
    adjDistance (splice H r) (vertex r i x) (vertex r i y) = adjDistance (H i) x y := by
  simp [adjDistance, (vertex_injective r i).eq_iff]

private theorem cross_distance {i j : I} (h : i ≠ j)
    (x : {v : V i // v ≠ r i}) (y : {v : V j // v ≠ r j}) :
    adjDistance (splice H r) (some ⟨i, x⟩) (some ⟨j, y⟩) = 2 := by
  simp [adjDistance, splice, spliceAdj, h]

omit [∀ i, DecidableEq (V i)] [∀ i, DecidableRel (H i).Adj] in
private theorem cross_not_adj {i j : I} (h : i ≠ j)
    (x : {v : V i // v ≠ r i}) (y : {v : V j // v ≠ r j}) :
    ¬ (splice H r).Adj (some ⟨i, x⟩) (some ⟨j, y⟩) := by
  simp [splice, spliceAdj, h]

variable [Fintype I] [∀ i, Fintype (V i)]

/-- Restrict a global selected set to a factor, including the common root
if and only if it belongs to that set. -/
def restrictSet (S : Finset (Vertex r)) (i : I) : Finset (V i) :=
  Finset.univ.filter fun x => vertex r i x ∈ S

/-- Assemble the disjoint nonroot fibers and insert the common root once. -/
def assemble (e : Bool) (A : ∀ i, Finset (V i)) : Finset (Vertex r) :=
  @Finset.filter (Vertex r) (fun x => match x with
    | none => e = true
    | some ⟨i, x⟩ => x.val ∈ A i) (fun x => by
      cases x with
      | none => exact inferInstanceAs (Decidable (e = true))
      | some x => exact inferInstanceAs (Decidable (x.2.val ∈ A x.1))) Finset.univ

omit [DecidableEq I] in
@[simp] private theorem mem_assemble_root (e : Bool) (A : ∀ i, Finset (V i)) :
    none ∈ assemble r e A ↔ e = true := by
  simp [assemble]

omit [DecidableEq I] in
@[simp] private theorem mem_assemble_nonroot (e : Bool) (A : ∀ i, Finset (V i))
    (i : I) (x : {v : V i // v ≠ r i}) :
    some ⟨i, x⟩ ∈ assemble r e A ↔ x.val ∈ A i := by
  simp [assemble]

private theorem restrict_assemble (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) (i : I) :
    restrictSet r (assemble r e A) i = A i := by
  ext x
  by_cases hx : x = r i
  · subst x
    simp [restrictSet, h]
  · simp [restrictSet, vertex, hx]

omit [Fintype I] in
private theorem restrict_root (S : Finset (Vertex r)) (i : I) :
    r i ∈ restrictSet r S i ↔ none ∈ S := by
  simp [restrictSet]

private theorem assemble_restrict (S : Finset (Vertex r)) :
    assemble r (decide (none ∈ S)) (restrictSet r S) = S := by
  ext x
  cases x with
  | none => simp
  | some x =>
    obtain ⟨i, x⟩ := x
    simp [restrictSet]

def bit (e : Bool) : ℕ := if e then 1 else 0

omit [DecidableEq I] in
/-- Cardinality of a predicate on the assembled set, split into the common
root and the mutually disjoint nonroot fibers. -/
private theorem count_assemble (e : Bool) (A : ∀ i, Finset (V i))
    (P : Vertex r → Prop) [DecidablePred P] :
    ((assemble r e A).filter P).card =
      (if e = true ∧ P none then 1 else 0) +
        ∑ i, (((A i).erase (r i)).filter fun z => P (vertex r i z)).card := by
  classical
  rw [assemble, Finset.filter_filter, Finset.card_filter, Fintype.sum_option, Fintype.sum_sigma]
  simp only [Finset.card_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ z : {v : V i // v ≠ r i}, if z.val ∈ A i ∧ P (vertex r i z.val) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      simp
    _ = ∑ z ∈ Finset.univ.erase (r i), if z ∈ A i ∧ P (vertex r i z) then 1 else 0 :=
      (Finset.sum_subtype (p := fun z : V i => z ≠ r i) (Finset.univ.erase (r i)) (by simp)
        (fun z => if z ∈ A i ∧ P (vertex r i z) then (1 : ℕ) else 0)).symm
    _ = _ := by
      rw [← Finset.sum_filter]
      rw [← Finset.sum_filter]
      congr 1
      ext z
      simp [and_assoc, and_comm]

omit [DecidableEq I] in
private theorem card_assemble (e : Bool) (A : ∀ i, Finset (V i)) :
    (assemble r e A).card = bit e + ∑ i, ((A i).erase (r i)).card := by
  simpa [bit] using count_assemble r e A (fun _ => True)

private theorem count_split {W : Type*} [DecidableEq W] (S : Finset W)
    (root : W) (P : W → Prop) [DecidablePred P] :
    (S.filter P).card =
      (if root ∈ S ∧ P root then 1 else 0) + ((S.erase root).filter P).card := by
  rw [Finset.filter_erase]
  by_cases h : root ∈ S ∧ P root
  · have hc := Finset.card_erase_add_one (Finset.mem_filter.mpr h)
    simp [h.1, h.2]
    omega
  · rw [ite_eq_right h, Finset.erase_eq_of_notMem (fun hm => h (Finset.mem_filter.mp hm))]
    simp

private theorem count_at_factor (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) (i : I)
    (P : Vertex r → Prop) [DecidablePred P] :
    ((assemble r e A).filter P).card =
      ((A i).filter fun z => P (vertex r i z)).card +
        ∑ j ∈ Finset.univ.erase i, (((A j).erase (r j)).filter fun z => P (vertex r j z)).card := by
  rw [count_assemble, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Nat.add_assoc, count_split (A i) (r i), vertex_root]
  simp only [h i]

private def neighbors (A : ∀ i, Finset (V i)) (i : I) : ℕ :=
  (((A i).erase (r i)).filter fun z => (H i).Adj z (r i)).card

private def nonneighbors (A : ∀ i, Finset (V i)) (i : I) : ℕ :=
  (outside (H i) ((A i).erase (r i)) (r i)).card

private def closedNonroot (A : ∀ i, Finset (V i)) (i : I) (x : V i) : ℕ :=
  (((A i).erase (r i)).filter fun z => adjDistance (H i) z x ≠ 2).card

private def penalty (e u v : Bool) : ℕ := if e = true ∧ u ≠ v then 1 else 0

private theorem distance_ne_two_iff {W : Type*} [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (z x : W) :
    adjDistance J z x ≠ 2 ↔ J.Adj z x ∨ z = x := by
  unfold adjDistance
  split <;> simp_all

omit [Fintype I] [∀ i, Fintype (V i)] in
private theorem nonroot_distance_to_root (i : I) (z : {v : V i // v ≠ r i}) :
    adjDistance (splice H r) (some ⟨i, z⟩) none =
      if (H i).Adj z.val (r i) then 1 else 2 := by
  by_cases ha : (H i).Adj z.val (r i) <;> simp [adjDistance, splice, spliceAdj, ha]

omit [Fintype I] [∀ i, Fintype (V i)] in
private theorem root_distance_to_nonroot (i : I) (x : {v : V i // v ≠ r i}) :
    adjDistance (splice H r) none (some ⟨i, x⟩) =
      if (H i).Adj (r i) x.val then 1 else 2 := by
  by_cases ha : (H i).Adj (r i) x.val <;> simp [adjDistance, splice, spliceAdj, ha]

private theorem same_nonroot_count (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) (i : I)
    (x y : {v : V i // v ≠ r i}) :
    (distinguishers (splice H r) (assemble r e A) (some ⟨i, x⟩) (some ⟨i, y⟩)).card =
      (distinguishers (H i) (A i) x.val y.val).card := by
  unfold distinguishers
  rw [count_at_factor r e A h i]
  have hlocal : ((A i).filter fun z =>
      adjDistance (splice H r) (vertex r i z) (some ⟨i, x⟩) ≠
        adjDistance (splice H r) (vertex r i z) (some ⟨i, y⟩)).card =
      ((A i).filter fun z => adjDistance (H i) z x.val ≠ adjDistance (H i) z y.val).card := by
    simp only [← vertex_nonroot r i x, ← vertex_nonroot r i y, local_distance]
  rw [hlocal]
  rw [Finset.sum_eq_zero]
  · simp
  · intro j hj
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro z hz
    have hz' := (Finset.mem_erase.mp hz).1
    have hji := (Finset.mem_erase.mp hj).1
    simp [vertex, hz', cross_distance H r hji ⟨z, hz'⟩]

private theorem mixed_count (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) (i : I) (x : {v : V i // v ≠ r i}) :
    (distinguishers (splice H r) (assemble r e A) none (some ⟨i, x⟩)).card =
      (distinguishers (H i) (A i) (r i) x.val).card +
        ∑ j ∈ Finset.univ.erase i, neighbors H r A j := by
  unfold distinguishers
  rw [count_at_factor r e A h i]
  have hl : ((A i).filter fun z =>
      adjDistance (splice H r) (vertex r i z) none ≠
        adjDistance (splice H r) (vertex r i z) (some ⟨i, x⟩)).card =
      ((A i).filter fun z => adjDistance (H i) z (r i) ≠ adjDistance (H i) z x.val).card := by
    simp only [← vertex_root r i, ← vertex_nonroot r i x, local_distance]
  rw [hl]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z hz
  have hz' := (Finset.mem_erase.mp hz).1
  have hji := (Finset.mem_erase.mp hj).1
  rw [vertex_nonroot r j ⟨z, hz'⟩, cross_distance H r hji, nonroot_distance_to_root]
  by_cases ha : (H j).Adj z (r j) <;> simp [ha]

private theorem cross_count (e : Bool) (A : ∀ i, Finset (V i))
    {i j : I} (hij : i ≠ j)
    (x : {v : V i // v ≠ r i}) (y : {v : V j // v ≠ r j}) :
    (distinguishers (splice H r) (assemble r e A) (some ⟨i, x⟩) (some ⟨j, y⟩)).card =
      closedNonroot H r A i x.val + closedNonroot H r A j y.val +
        penalty e (decide ((H i).Adj (r i) x.val)) (decide ((H j).Adj (r j) y.val)) := by
  unfold distinguishers
  rw [count_assemble]
  let f (l : I) := (((A l).erase (r l)).filter fun z =>
    adjDistance (splice H r) (vertex r l z) (some ⟨i, x⟩) ≠
      adjDistance (splice H r) (vertex r l z) (some ⟨j, y⟩)).card
  change _ + ∑ l, f l = _
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  have hi : f i = closedNonroot H r A i x.val := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro z hz
    have hn := (Finset.mem_erase.mp hz).1
    rw [← vertex_nonroot r i x, local_distance, vertex_nonroot r i ⟨z, hn⟩,
      cross_distance H r hij]
  have hj : f j = closedNonroot H r A j y.val := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro z hz
    have hn := (Finset.mem_erase.mp hz).1
    rw [← vertex_nonroot r j y, local_distance, vertex_nonroot r j ⟨z, hn⟩,
      cross_distance H r (Ne.symm hij)]
    exact ne_comm
  have ho : ∑ l ∈ (Finset.univ.erase i).erase j, f l = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hlj := (Finset.mem_erase.mp hl).1
    have hli := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro z hz
    have hn := (Finset.mem_erase.mp hz).1
    rw [vertex_nonroot r l ⟨z, hn⟩, cross_distance H r hli, cross_distance H r hlj]
    simp
  rw [hi, hj, ho, root_distance_to_nonroot, root_distance_to_nonroot]
  by_cases hx : (H i).Adj (r i) x.val <;> by_cases hy : (H j).Adj (r j) y.val <;>
    cases e <;> simp [hx, hy, penalty] <;> omega

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (V i)] in
private theorem external_nonroot (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) (i : I) (x : {v : V i // v ≠ r i}) (p : Bool) :
    localExternal (H i) (r i) (A i) x.val p =
      closedNonroot H r A i x.val + penalty e (decide ((H i).Adj (r i) x.val)) p := by
  unfold localExternal
  rw [count_split (A i) (r i)]
  simp only [h i]
  have hc : (((A i).erase (r i)).filter fun z =>
      adjDistance (H i) z x.val ≠ externalDistance (r i) p z).card =
        closedNonroot H r A i x.val := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro z hz
    simp [externalDistance, rootType, (Finset.mem_erase.mp hz).1]
  rw [hc]
  by_cases ha : (H i).Adj (r i) x.val <;> cases p <;> cases e <;>
    simp [adjDistance, Ne.symm x.property, ha, externalDistance, rootType, penalty] <;> omega

/-- The single shared-root contribution is recovered by the smaller of
the two sums using the same external-comparison bit. -/
private theorem cross_min_count (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) {i j : I} (hij : i ≠ j)
    (x : {v : V i // v ≠ r i}) (y : {v : V j // v ≠ r j}) :
    (distinguishers (splice H r) (assemble r e A) (some ⟨i, x⟩) (some ⟨j, y⟩)).card =
      min (localExternal (H i) (r i) (A i) x.val false +
          localExternal (H j) (r j) (A j) y.val false)
        (localExternal (H i) (r i) (A i) x.val true +
          localExternal (H j) (r j) (A j) y.val true) := by
  rw [cross_count H r e A hij]
  simp only [external_nonroot H r e A h]
  cases e <;> cases decide ((H i).Adj (r i) x.val) <;>
    cases decide ((H j).Adj (r j) y.val) <;> simp [penalty] <;> omega

private theorem cross_threshold (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) {i j : I} (hij : i ≠ j)
    (x : {v : V i // v ≠ r i}) (y : {v : V j // v ≠ r j}) (k : ℕ) :
    k ≤ (distinguishers (splice H r) (assemble r e A) (some ⟨i, x⟩) (some ⟨j, y⟩)).card ↔
      ∀ p : Bool, k ≤ localExternal (H i) (r i) (A i) x.val p +
        localExternal (H j) (r j) (A j) y.val p := by
  rw [cross_min_count H r e A h hij, le_min_iff]
  constructor
  · intro h p
    cases p
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h false, h true⟩

private theorem outside_nonroot_count (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) (i : I) (x : {v : V i // v ≠ r i}) :
    (outside (splice H r) (assemble r e A) (some ⟨i, x⟩)).card =
      (outside (H i) (A i) x.val).card + ∑ j ∈ Finset.univ.erase i, ((A j).erase (r j)).card := by
  unfold outside
  rw [count_at_factor r e A h i]
  simp only [← vertex_nonroot r i x, local_adj]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.filter_true_of_mem]
  intro z hz
  have hn := (Finset.mem_erase.mp hz).1
  rw [vertex_nonroot r j ⟨z, hn⟩, vertex_nonroot r i x]
  exact cross_not_adj H r (Finset.mem_erase.mp hj).1 _ _

private theorem closed_nonroot_count (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) (i : I) (x : {v : V i // v ≠ r i}) :
    ((assemble r e A).filter fun z => (splice H r).Adj z (some ⟨i, x⟩) ∨ z = some ⟨i, x⟩).card =
      localExternal (H i) (r i) (A i) x.val false := by
  simp only [← distance_ne_two_iff]
  rw [count_at_factor r e A h i]
  simp only [← vertex_nonroot r i x, local_distance]
  have hz : (∑ j ∈ Finset.univ.erase i, (((A j).erase (r j)).filter fun z =>
      adjDistance (splice H r) (vertex r j z) (vertex r i x.val) ≠ 2).card) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro z hz
    have hn := (Finset.mem_erase.mp hz).1
    rw [vertex_nonroot r j ⟨z, hn⟩, vertex_nonroot r i x,
      cross_distance H r (Finset.mem_erase.mp hj).1]
    simp
  rw [hz, Nat.add_zero]
  simp [localExternal, externalDistance]

private theorem outside_root_count (e : Bool) (A : ∀ i, Finset (V i)) :
    (outside (splice H r) (assemble r e A) none).card =
      bit e + ∑ i, nonneighbors H r A i := by
  unfold outside
  rw [count_assemble]
  simp only [SimpleGraph.irrefl, not_false_eq_true, and_true, bit]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z _
  simp only [← vertex_root r i, local_adj]

private theorem closed_root_count (e : Bool) (A : ∀ i, Finset (V i)) :
    ((assemble r e A).filter fun z => (splice H r).Adj z none ∨ z = none).card =
      bit e + ∑ i, neighbors H r A i := by
  rw [count_assemble]
  simp only [or_true, and_true, bit]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z hz
  have hn := (Finset.mem_erase.mp hz).1
  simp only [← vertex_root r i, local_adj, (vertex_injective r i).eq_iff, hn, or_false]

def profiles (k : ℕ) (A : ∀ i, Finset (V i)) : I → Row k :=
  fun i => signature (H i) (r i) k (A i)

/-- The residual root-neighbor count in a row. -/
def L {k : ℕ} (e : Bool) (q : Row k) : ℕ := (q.external true false).val - bit e

/-- The residual root-nonneighbor count in a row. -/
def R {k : ℕ} (e : Bool) (q : Row k) : ℕ := (q.outside true).val - bit e

/-- Tests expressed solely in terms of the common root bit and the factor rows. -/
def Compatible {k : ℕ} (a b : ℕ) (e : Bool) (Q : I → Row k) : Prop :=
  (∀ i, (Q i).root = e) ∧
  (∀ i, k ≤ ((Q i).within false).val) ∧
  (∀ i, k ≤ ((Q i).within true).val + ∑ j ∈ Finset.univ.erase i, L e (Q j)) ∧
  (∀ i j, i ≠ j → ∀ p : Bool, k ≤
    ((Q i).external false p).val + ((Q j).external false p).val) ∧
  (∀ i, a ≤ ((Q i).outside false).val + ∑ j ∈ Finset.univ.erase i, (Q j).nonroot.val) ∧
  (∀ i, b ≤ ((Q i).external false false).val) ∧
  (a ≤ bit e + ∑ i, R e (Q i)) ∧
  (b ≤ bit e + ∑ i, L e (Q i))

private theorem root_targets {W : Type*} [Fintype W] [DecidableEq W] (root : W) :
    targets root true = {root} := by
  ext x
  simp [targets, rootType]

private theorem min_add_sub (k e n : ℕ) :
    min k (e + n) - e = min (k - e) n := by omega

omit [DecidableEq I] [Fintype I] in
private theorem root_fields (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) (k : ℕ) (i : I) :
    L e (profiles H r k A i) = min (k - bit e) (neighbors H r A i) ∧
    R e (profiles H r k A i) = min (k - bit e) (nonneighbors H r A i) := by
  have hl : localExternal (H i) (r i) (A i) (r i) false = bit e + neighbors H r A i := by
    unfold localExternal
    rw [count_split (A i) (r i)]
    simp only [h i, externalDistance, Bool.and_false, Bool.false_eq_true, ite_false,
      distance_ne_two_iff, SimpleGraph.irrefl, or_true, and_true, bit]
    congr 1
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro z hz
    simp [(Finset.mem_erase.mp hz).1]
  have hr : (outside (H i) (A i) (r i)).card = bit e + nonneighbors H r A i := by
    unfold outside
    rw [count_split (A i) (r i)]
    simp [h i, bit, nonneighbors, outside]
  simp [L, R, profiles, signature, root_targets, minimum, cap, hl, hr, min_add_sub]

private theorem minimum_threshold {W : Type*} (T : Finset W) (f : W → ℕ)
    {k t : ℕ} (ht : t ≤ k) :
    t ≤ (minimum k T f).val ↔ ∀ x ∈ T, t ≤ f x := by
  let q : Fin (k + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
  change q ≤ minimum k T f ↔ _
  rw [minimum, Finset.le_inf_iff]
  simp [Fin.le_def, q, cap, ht]

private theorem minimum_add_threshold {W : Type*} (T : Finset W) (f : W → ℕ)
    {k t : ℕ} (ht : t ≤ k) (c : ℕ) :
    t ≤ (minimum k T f).val + c ↔ ∀ x ∈ T, t ≤ f x + c := by
  have hres : t - c ≤ k := (Nat.sub_le t c).trans ht
  simpa only [Nat.sub_le_iff_le_add] using minimum_threshold T f hres

private theorem two_minimum_threshold {W X : Type*} (T : Finset W) (U : Finset X)
    (f : W → ℕ) (g : X → ℕ) (k : ℕ) :
    k ≤ (minimum k T f).val + (minimum k U g).val ↔
      ∀ x ∈ T, ∀ y ∈ U, k ≤ f x + g y := by
  rw [minimum_add_threshold T f le_rfl]
  constructor
  · intro h x hx
    have h' := h x hx
    rw [Nat.add_comm, minimum_add_threshold U g le_rfl] at h'
    simpa only [Nat.add_comm] using h'
  · intro h x hx
    rw [Nat.add_comm, minimum_add_threshold U g le_rfl]
    intro y hy
    simpa only [Nat.add_comm] using h x hx y hy

private theorem cap_sum_threshold {X : Type*} (s : Finset X) (f : X → ℕ)
    {d t : ℕ} (ht : t ≤ d) :
    t ≤ ∑ i ∈ s, min d (f i) ↔ t ≤ ∑ i ∈ s, f i := by
  constructor
  · exact fun h => h.trans (Finset.sum_le_sum fun _ _ => min_le_right _ _)
  · intro h
    by_cases hall : ∀ i ∈ s, f i ≤ d
    · rw [Finset.sum_congr rfl (fun i hi => min_eq_right (hall i hi))]
      exact h
    · push Not at hall
      obtain ⟨i, hi, hdi⟩ := hall
      have hl : min d (f i) ≤ ∑ j ∈ s, min d (f j) :=
        Finset.single_le_sum (f := fun j => min d (f j)) (fun _ _ => Nat.zero_le _) hi
      rw [min_eq_left hdi.le] at hl
      exact ht.trans hl

private theorem cap_sum_with_offset {X : Type*} (s : Finset X) (f : X → ℕ)
    {d t c : ℕ} (ht : t - c ≤ d) :
    t ≤ c + ∑ i ∈ s, min d (f i) ↔ t ≤ c + ∑ i ∈ s, f i := by
  simpa only [Nat.sub_le_iff_le_add, Nat.add_comm] using cap_sum_threshold s f ht

private theorem nonroot_pairs {W : Type*} [Fintype W] [DecidableEq W] (root x y : W) :
    (x, y) ∈ pairs root false ↔ x ≠ y ∧ x ≠ root ∧ y ≠ root := by
  by_cases hx : x = root <;> by_cases hy : y = root <;>
    simp_all [pairs, rootType]

private theorem mixed_pairs {W : Type*} [Fintype W] [DecidableEq W] (root x y : W) :
    (x, y) ∈ pairs root true ↔ (x = root ∧ y ≠ root) ∨ (y = root ∧ x ≠ root) := by
  by_cases hx : x = root
  · subst x
    by_cases hy : y = root <;> simp [pairs, rootType, hy, Ne.symm]
  · by_cases hy : y = root
    · subst y
      simp [pairs, rootType, hx]
    · simp [pairs, rootType, hx, hy]

private theorem nonroot_targets {W : Type*} [Fintype W] [DecidableEq W] (root x : W) :
    x ∈ targets root false ↔ x ≠ root := by
  simp [targets, rootType]

private theorem distinguisher_symm {W : Type*} [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (S : Finset W) (x y : W) :
    distinguishers J S x y = distinguishers J S y x := by
  ext z
  simp [distinguishers, ne_comm]

omit [DecidableEq I] [Fintype I] in
private theorem within_false_iff (A : ∀ i, Finset (V i)) (k : ℕ) (i : I) :
    k ≤ ((profiles H r k A i).within false).val ↔
      ∀ x y : {v : V i // v ≠ r i}, x ≠ y →
        k ≤ (distinguishers (H i) (A i) x.val y.val).card := by
  change k ≤ (minimum k (pairs (r i) false) _).val ↔ _
  rw [minimum_threshold _ _ le_rfl]
  constructor
  · intro h x y hxy
    exact h (x.val, y.val) ((nonroot_pairs (r i) x.val y.val).mpr
      ⟨fun he => hxy (Subtype.ext he), x.property, y.property⟩)
  · rintro h ⟨x, y⟩ hp
    obtain ⟨hxy, hx, hy⟩ := (nonroot_pairs (r i) x y).mp hp
    exact h ⟨x, hx⟩ ⟨y, hy⟩ (fun he => hxy (congrArg Subtype.val he))

omit [DecidableEq I] [Fintype I] in
private theorem within_true_iff (A : ∀ i, Finset (V i)) (i : I)
    {k t : ℕ} (ht : t ≤ k) (c : ℕ) :
    t ≤ ((profiles H r k A i).within true).val + c ↔
      ∀ x : {v : V i // v ≠ r i},
        t ≤ (distinguishers (H i) (A i) (r i) x.val).card + c := by
  change t ≤ (minimum k (pairs (r i) true) _).val + c ↔ _
  rw [minimum_add_threshold _ _ ht]
  constructor
  · intro h x
    exact h (r i, x.val) ((mixed_pairs (r i) (r i) x.val).mpr (Or.inl ⟨rfl, x.property⟩))
  · rintro h ⟨x, y⟩ hp
    rcases (mixed_pairs (r i) x y).mp hp with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
    · exact h ⟨y, hy⟩
    · rw [distinguisher_symm]
      exact h ⟨x, hx⟩

omit [DecidableEq I] [Fintype I] in
/-- Even an empty mixed-pair class has a minimum at least the selected-root bit
when k is positive. -/
private theorem within_true_ge_bit (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) {k : ℕ} (hk : 0 < k) (i : I) :
    bit e ≤ ((profiles H r k A i).within true).val := by
  have hb : bit e ≤ k := by cases e <;> simp [bit]; omega
  rw [← Nat.add_zero (((profiles H r k A i).within true).val),
    within_true_iff H r A i hb]
  intro x
  cases e with
  | false => simp [bit]
  | true =>
    have hm : r i ∈ distinguishers (H i) (A i) (r i) x.val := by
      refine Finset.mem_filter.mpr ⟨(h i).mpr rfl, ?_⟩
      by_cases ha : (H i).Adj (r i) x.val <;>
        simp [adjDistance, Ne.symm x.property, ha]
    have hc := Finset.card_pos.mpr ⟨r i, hm⟩
    simpa [bit] using hc

private theorem mixed_row_iff (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) {k : ℕ} (hk : 0 < k) (i : I) :
    k ≤ ((profiles H r k A i).within true).val +
      ∑ j ∈ Finset.univ.erase i, L e (profiles H r k A j) ↔
      ∀ x : {v : V i // v ≠ r i},
        k ≤ (distinguishers (splice H r) (assemble r e A) none (some ⟨i, x⟩)).card := by
  have hres : k - ((profiles H r k A i).within true).val ≤ k - bit e :=
    Nat.sub_le_sub_left (within_true_ge_bit H r e A h hk i) k
  simp only [(root_fields H r e A h k _).1]
  rw [cap_sum_with_offset _ (neighbors H r A) hres, within_true_iff H r A i le_rfl]
  simp only [mixed_count H r e A h]

private theorem cross_row_iff (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) (k : ℕ) {i j : I} (hij : i ≠ j) :
    (∀ p : Bool, k ≤ ((profiles H r k A i).external false p).val +
      ((profiles H r k A j).external false p).val) ↔
      ∀ (x : {v : V i // v ≠ r i}) (y : {v : V j // v ≠ r j}),
        k ≤ (distinguishers (splice H r) (assemble r e A) (some ⟨i, x⟩) (some ⟨j, y⟩)).card := by
  simp only [profiles, signature, two_minimum_threshold, nonroot_targets,
    cross_threshold H r e A h hij]
  constructor
  · intro hp x y p
    exact hp p x.val x.property y.val y.property
  · intro hxy p x hx y hy
    exact hxy ⟨x, hx⟩ ⟨y, hy⟩ p

private theorem outside_row_iff (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) {k a : ℕ} (ha : a ≤ k) (i : I) :
    a ≤ ((profiles H r k A i).outside false).val +
      ∑ j ∈ Finset.univ.erase i, (profiles H r k A j).nonroot.val ↔
      ∀ x : {v : V i // v ≠ r i},
        a ≤ (outside (splice H r) (assemble r e A) (some ⟨i, x⟩)).card := by
  change a ≤ (minimum k (targets (r i) false) _).val +
    ∑ j ∈ Finset.univ.erase i, min k ((A j).erase (r j)).card ↔ _
  rw [cap_sum_with_offset _ (fun j => ((A j).erase (r j)).card) ((Nat.sub_le _ _).trans ha),
    minimum_add_threshold _ _ ha]
  simp only [nonroot_targets, outside_nonroot_count H r e A h]
  exact ⟨fun hl x => hl x.val x.property, fun hr x hx => hr ⟨x, hx⟩⟩

private theorem closed_row_iff (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) {k b : ℕ} (hb : b ≤ k) (i : I) :
    b ≤ ((profiles H r k A i).external false false).val ↔
      ∀ x : {v : V i // v ≠ r i},
        b ≤ ((assemble r e A).filter fun z =>
          (splice H r).Adj z (some ⟨i, x⟩) ∨ z = some ⟨i, x⟩).card := by
  change b ≤ (minimum k (targets (r i) false) _).val ↔ _
  rw [minimum_threshold _ _ hb]
  simp only [nonroot_targets, closed_nonroot_count H r e A h]
  exact ⟨fun hl x => hl x.val x.property, fun hr x hx => hr ⟨x, hx⟩⟩

/-- For a family of actual local sets with one common root membership bit,
the preregistered row inequalities are equivalent to global feasibility. -/
theorem feasible_iff_compatible (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) {k a b : ℕ}
    (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k) :
    Feasible (splice H r) k a b (assemble r e A) ↔ Compatible a b e (profiles H r k A) := by
  have he : ∀ i, (profiles H r k A i).root = e := by
    intro i
    cases e <;> simp_all [profiles, signature]
  have hor : a ≤ bit e + ∑ i, R e (profiles H r k A i) ↔
      a ≤ (outside (splice H r) (assemble r e A) none).card := by
    simp only [(root_fields H r e A h k _).2, outside_root_count]
    exact cap_sum_with_offset _ (nonneighbors H r A) (Nat.sub_le_sub_right ha _)
  have hcr : b ≤ bit e + ∑ i, L e (profiles H r k A i) ↔
      b ≤ ((assemble r e A).filter fun z => (splice H r).Adj z none ∨ z = none).card := by
    simp only [(root_fields H r e A h k _).1, closed_root_count]
    exact cap_sum_with_offset _ (neighbors H r A) (Nat.sub_le_sub_right hb _)
  constructor
  · rintro ⟨hg, ho, hc⟩
    refine ⟨he, ?_, ?_, ?_, ?_, ?_, hor.mpr (ho none), hcr.mpr (hc none)⟩
    · intro i
      apply (within_false_iff H r A k i).mpr
      intro x y hxy
      rw [← same_nonroot_count H r e A h i x y]
      exact hg _ _ (fun heq => hxy (by simpa using heq))
    · intro i
      apply (mixed_row_iff H r e A h hk i).mpr
      intro x
      exact hg _ _ (by simp)
    · intro i j hij
      apply (cross_row_iff H r e A h k hij).mpr
      intro x y
      exact hg _ _ (fun heq => hij (by simpa using congrArg (Option.map Sigma.fst) heq))
    · intro i
      exact (outside_row_iff H r e A h ha i).mpr fun x => ho _
    · intro i
      exact (closed_row_iff H r e A h hb i).mpr fun x => hc _
  · rintro ⟨_, hsame, hmixed, hcross, ho, hc, horoot, hcroot⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact False.elim (hxy rfl)
        | some y => exact (mixed_row_iff H r e A h hk y.1).mp (hmixed y.1) y.2
      | some x =>
        cases y with
        | none =>
          rw [distinguisher_symm]
          exact (mixed_row_iff H r e A h hk x.1).mp (hmixed x.1) x.2
        | some y =>
          obtain ⟨i, x⟩ := x
          obtain ⟨j, y⟩ := y
          by_cases hij : i = j
          · subst j
            rw [same_nonroot_count H r e A h i x y]
            exact (within_false_iff H r A k i).mp (hsame i) x y
              (fun heq => hxy (by subst y; rfl))
          · exact (cross_row_iff H r e A h k hij).mp (hcross i j hij) x y
    · intro x
      cases x with
      | none => exact hor.mp horoot
      | some x => exact (outside_row_iff H r e A h ha x.1).mp (ho x.1) x.2
    · intro x
      cases x with
      | none => exact hcr.mp hcroot
      | some x => exact (closed_row_iff H r e A h hb x.1).mp (hc x.1) x.2

/-- The rows of a global selected set satisfy the tests exactly when
the set itself is feasible. -/
theorem feasible_iff_restricted_rows (S : Finset (Vertex r)) {k a b : ℕ}
    (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k) :
    Feasible (splice H r) k a b S ↔
      Compatible a b (decide (none ∈ S)) (profiles H r k (restrictSet r S)) := by
  have hr : ∀ i, r i ∈ restrictSet r S i ↔ decide (none ∈ S) = true := by
    intro i
    simp [restrict_root]
  simpa only [assemble_restrict] using
    feasible_iff_compatible H r (decide (none ∈ S)) (restrictSet r S) hr hk ha hb

private theorem rowCost_le_realization {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (root : W) (k : ℕ) (S : Finset W) :
    rowCost J root (signature J root k S) ≤ (S.card : ℕ∞) := by
  unfold rowCost
  apply Finset.min_le
  exact Finset.mem_image.mpr ⟨S, by simp, rfl⟩

private theorem realize_minimum {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (root : W) {k : ℕ} (q : Row k)
    (h : rowCost J root q ≠ ⊤) :
    ∃ S, signature J root k S = q ∧ (S.card : ℕ∞) = rowCost J root q := by
  let T := (Finset.univ.powerset.filter fun S => signature J root k S = q).image Finset.card
  change T.min ≠ ⊤ at h
  have hn : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun he => h (by rw [he, Finset.min_empty]))
  obtain ⟨n, hmin⟩ := Finset.min_of_nonempty hn
  obtain ⟨S, hS, hc⟩ := Finset.mem_image.mp (Finset.mem_of_min hmin)
  exact ⟨S, (Finset.mem_filter.mp hS).2, by change (S.card : WithTop ℕ) = T.min; rw [hc, hmin]; rfl⟩

/-- The sum of row costs with each local root contribution removed and the
common root counted once. A summand of infinite cost remains infinite. -/
def totalCost {k : ℕ} (e : Bool) (Q : I → Row k) (cost : I → Row k → ℕ∞) : ℕ∞ :=
  (bit e : ℕ∞) + ∑ i, (cost i (Q i) - (bit e : ℕ∞))

omit [DecidableEq I] in
private theorem card_assemble_as_cost (e : Bool) (A : ∀ i, Finset (V i))
    (h : ∀ i, r i ∈ A i ↔ e = true) (k : ℕ) :
    ((assemble r e A).card : ℕ∞) =
      totalCost e (profiles H r k A) (fun i _ => ((A i).card : ℕ∞)) := by
  rw [card_assemble, Nat.cast_add, Nat.cast_sum, totalCost]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← ENat.natCast_sub]
  congr 1
  cases e with
  | false =>
    have hn : r i ∉ A i := by simpa using h i
    simp [bit, Finset.erase_eq_of_notMem hn]
  | true => simp [bit, Finset.card_erase_of_mem ((h i).mpr rfl)]

omit [DecidableEq I] [Fintype I] in
private theorem signature_root_iff (e : Bool) (A : ∀ i, Finset (V i)) (k : ℕ) (i : I) :
    (profiles H r k A i).root = e ↔ (r i ∈ A i ↔ e = true) := by
  cases e <;> simp [profiles, signature]

omit [DecidableEq I] in
private theorem finite_cost_of_total {k : ℕ} (e : Bool) (Q : I → Row k)
    (cost : I → Row k → ℕ∞) (h : totalCost e Q cost < ⊤) (i : I) : cost i (Q i) ≠ ⊤ := by
  rw [totalCost, ENat.add_lt_top, ENat.sum_lt_top] at h
  intro ht
  simpa [ht] using (h.2 i (Finset.mem_univ i)).ne

/-- For every finite budget the row program succeeds exactly when the splice
has a feasible selected set within that budget. -/
theorem budget_iff (k a b B : ℕ) (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k) :
    (∃ S : Finset (Vertex r), Feasible (splice H r) k a b S ∧ S.card ≤ B) ↔
    (∃ (e : Bool) (Q : I → Row k), Compatible a b e Q ∧
      totalCost e Q (fun i => rowCost (H i) (r i)) ≤ (B : ℕ∞)) := by
  classical
  constructor
  · rintro ⟨S, hS, hB⟩
    let e := decide (none ∈ S)
    let A := restrictSet r S
    have hra : ∀ i, r i ∈ A i ↔ e = true := fun i => by simp [A, e, restrict_root]
    have hSA : assemble r e A = S := assemble_restrict r S
    refine ⟨e, profiles H r k A, (feasible_iff_restricted_rows H r S hk ha hb).mp hS, ?_⟩
    calc
      _ ≤ totalCost e (profiles H r k A) (fun i _ => ((A i).card : ℕ∞)) := by
        unfold totalCost
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro i _
        exact tsub_le_tsub_right (rowCost_le_realization (H i) (r i) k (A i)) _
      _ = (S.card : ℕ∞) := by rw [← card_assemble_as_cost H r e A hra k, hSA]
      _ ≤ (B : ℕ∞) := by exact_mod_cast hB
  · rintro ⟨e, Q, hQ, hB⟩
    have hfin : ∀ i, rowCost (H i) (r i) (Q i) ≠ ⊤ :=
      finite_cost_of_total e Q _ (hB.trans_lt (ENat.natCast_lt_top B))
    choose A hsig hcard using fun i => realize_minimum (H i) (r i) (Q i) (hfin i)
    have hp : profiles H r k A = Q := funext hsig
    have hra : ∀ i, r i ∈ A i ↔ e = true := fun i =>
      (signature_root_iff H r e A k i).mp ((congrArg Row.root (hsig i)).trans (hQ.1 i))
    refine ⟨assemble r e A, ?_, ?_⟩
    · apply (feasible_iff_restricted_rows H r _ hk ha hb).mpr
      have hbit : decide (none ∈ assemble r e A) = e := by cases e <;> simp
      rw [hbit, show restrictSet r (assemble r e A) = A from
        funext (restrict_assemble r e A hra), hp]
      exact hQ
    have hc := card_assemble_as_cost H r e A hra k
    rw [hp] at hc
    simp only [totalCost, hcard] at hc
    exact_mod_cast (hc.le.trans hB)

instance compatibleDecidable {k : ℕ} (a b : ℕ) (e : Bool) (Q : I → Row k) :
    Decidable (Compatible a b e Q) := by
  unfold Compatible
  infer_instance

/-- Finite optimization of the given factor tables. -/
def optimize {k : ℕ} (a b : ℕ) (rows : I → Finset (Row k))
    (cost : I → Row k → ℕ∞) : ℕ∞ :=
  Finset.inf (α := WithTop ℕ)
    ((Finset.univ.product (Fintype.piFinset rows)).filter fun q : Bool × (I → Row k) =>
      Compatible a b q.1 q.2) fun q => (show WithTop ℕ from totalCost q.1 q.2 cost)

def tableEntry (k a b : ℕ) : ℕ∞ :=
  optimize a b (fun i => RootedProductAdjacencyTable.factorRows (H i) (r i) k)
    (fun i => rowCost (H i) (r i))

private theorem tableEntry_le_iff (k a b B : ℕ) :
    tableEntry H r k a b ≤ (B : ℕ∞) ↔
    ∃ (e : Bool) (Q : I → Row k), Compatible a b e Q ∧
      totalCost e Q (fun i => rowCost (H i) (r i)) ≤ (B : ℕ∞) := by
  change Finset.inf (α := WithTop ℕ) _ _ ≤ (B : WithTop ℕ) ↔ _
  rw [Finset.inf_le_iff (by simp : (B : WithTop ℕ) < ⊤)]
  constructor
  · rintro ⟨⟨e, Q⟩, hmem, hcost⟩
    exact ⟨e, Q, (Finset.mem_filter.mp hmem).2, hcost⟩
  · rintro ⟨e, Q, hQ, hcost⟩
    refine ⟨(e, Q), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, hQ⟩, hcost⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨S, hS, _⟩ := realize_minimum (H i) (r i) (Q i)
      (finite_cost_of_total e Q _ (hcost.trans_lt (ENat.natCast_lt_top B)) i)
    exact Finset.mem_image.mpr ⟨S, by simp, hS⟩

private theorem entry_budget {W : Type*} [DecidableEq W] (J : SimpleGraph W)
    [DecidableRel J.Adj] (k a b B : ℕ) :
    adjacencyEntry J k a b ≤ (B : ℕ∞) ↔ ∃ S, Feasible J k a b S ∧ S.card ≤ B := by
  unfold adjacencyEntry
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top B), iInf_lt_iff]
  constructor
  · rintro ⟨⟨S, hs⟩, hB⟩
    refine ⟨S, hs, ?_⟩
    exact_mod_cast (ENat.lt_add_one_iff (ENat.natCast_ne_top B)).mp hB
  · rintro ⟨S, hs, hB⟩
    exact ⟨⟨S, hs⟩, (ENat.lt_add_one_iff (ENat.natCast_ne_top B)).mpr (by exact_mod_cast hB)⟩

/-- All entries of the adjacency table, including infinity, are exactly the
finite row optimization for the splice. -/
theorem adjacencyEntry_eq_tableEntry (k a b : ℕ) (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k) :
    adjacencyEntry (splice H r) k a b = tableEntry H r k a b := by
  apply eq_of_forall_ge_iff
  intro B
  induction B using ENat.recTopCoe with
  | top => simp
  | coe n =>
    rw [entry_budget, tableEntry_le_iff]
    exact budget_iff H r k a b n hk ha hb

end D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable
