/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Lattice/TreeDemands
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Tree Demands for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.HallTreeSurjection
import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.CloneFibers

set_option autoImplicit false
open Finset MatrixTransportation MatrixEhrhartZeta
open scoped Classical

open MatrixTransportation (swapEdges edgeSwap)

namespace ThawinrakSquarefree

variable {C R : Type*} [Fintype C] [Fintype R]

/-- One distinct singleton filler for every right vertex. -/
def withFillers (q : C → R → Prop) : C ⊕ R → R → Prop
  | .inl c, j => q c j
  | .inr k, j => k = j

abbrev SquarefreeHall (q : C → R → Prop) :=
  {a : ThawinrakLatticeCount.TotalHall q (Fintype.card R) // ∀ u, a.1.1 u ≤ 1}

omit [Fintype C] in
theorem augmented_neighbors (q : C → R → Prop) {S : Finset (C ⊕ R)} (hS : S.Nonempty) :
    neighbors (fun v u => augmented q u v) S =
      (neighbors (fun j u => withFillers q u j) S).insertNone := by
  ext v
  cases v with
  | none =>
    constructor
    · intro _
      exact none_mem_insertNone
    · intro _
      obtain ⟨u, hu⟩ := hS
      exact (mem_neighbors ..).mpr ⟨u, hu, trivial⟩
  | some j =>
    simp only [mem_neighbors, some_mem_insertNone]
    apply exists_congr
    rintro (c | k) <;> rfl

/-- Strict Hall on the tree graph drops the extra root to become weak Hall
on the graph with fillers, with total equal to the number of columns. -/
noncomputable def strictEquivTotalHall (q : C → R → Prop) :
    StrictHallDemands (fun v u => augmented q u v) ≃
      ThawinrakLatticeCount.TotalHall (withFillers q) (Fintype.card R) where
  toFun a := ⟨⟨a.1, fun S => by
    by_cases hS : S.Nonempty
    · have hs := a.2.2 S hS
      rw [augmented_neighbors q hS, card_insertNone] at hs
      omega
    · simp [not_nonempty_iff_eq_empty.mp hS]⟩, by
      have hs := a.2.1
      simp only [Fintype.card_option] at hs
      change (∑ i, a.1 i) = Fintype.card R
      omega⟩
  invFun a := ⟨a.1.1, by
    constructor
    · rw [Fintype.card_option, a.2]
    · intro S hS
      rw [augmented_neighbors q hS, card_insertNone]
      exact Nat.lt_succ_of_le (a.1.2 S)⟩
  left_inv a := Subtype.ext rfl
  right_inv a := Subtype.ext (Subtype.ext rfl)

variable (q : C → R → Prop) [LinearOrder (Edge (augmented q))]

noncomputable def treeEquivStrict :
    AdmissibleTrees (augmented q) ≃ StrictHallDemands (fun v u => augmented q u v) := by
  by_cases h : Nonempty (C ⊕ R)
  · letI := h
    exact admissibleTreesEquivLeft (augmented q) none
  · letI : IsEmpty (C ⊕ R) := not_nonempty_iff.mp h
    letI : IsEmpty R := Function.isEmpty (Sum.inr : R → C ⊕ R)
    let z : HallDemands q := ⟨fun _ => 0, by simp⟩
    letI : Unique (AdmissibleTrees (augmented q)) :=
      ⟨⟨(hallEmbeddingSquarefreeTrees q z).1⟩,
        fun T => Subtype.ext (funext fun e => isEmptyElim e.val.1)⟩
    letI : Unique (StrictHallDemands (fun v u => augmented q u v)) :=
      ⟨⟨⟨fun _ => 0, by simp, fun S hS => (hS.elim fun u _ => isEmptyElim u)⟩⟩,
        fun a => Subtype.ext (funext fun u => isEmptyElim u)⟩
    exact Equiv.ofUnique _ _

theorem treeEquivStrict_apply (T : AdmissibleTrees (augmented q)) (u : C ⊕ R) :
    (treeEquivStrict q T).1 u = (incidentEdges T.1 u).card - 1 := by
  unfold treeEquivStrict
  split
  · change rightDegreeMinusOne (swapEdges T.1) u = _
    unfold rightDegreeMinusOne
    congr 1
    rw [incidentEdges, card_filter, card_filter]
    apply Fintype.sum_equiv (edgeSwap (augmented q)).symm
    intro e
    simp [swapEdges, edgeSwap, eq_comm, and_comm]
  · rename_i h
    exact (h ⟨u⟩).elim

/-- Reading degree minus one on the same trees identifies their degree bound
with squarefree total Hall vectors on the graph with singleton fillers. -/
noncomputable def squarefreeTreesEquivDemands : SquarefreeTrees q ≃ SquarefreeHall (withFillers q) :=
  Equiv.subtypeEquiv ((treeEquivStrict q).trans (strictEquivTotalHall q)) fun T => by
    have hcard (u : C ⊕ R) :
        (univ.filter (fun e : Edge (augmented q) => T.1 e ∧ e.val.1 = u)).card =
          (incidentEdges T.1 u).card := by
      congr 1
      ext e
      simp [incidentEdges]
    change (∀ u, (univ.filter (fun e : Edge (augmented q) => T.1 e ∧ e.val.1 = u)).card ≤ 2) ↔
      ∀ u, (treeEquivStrict q T).1 u ≤ 1
    simp only [hcard, treeEquivStrict_apply]
    exact forall_congr' fun u => by omega

end ThawinrakSquarefree

