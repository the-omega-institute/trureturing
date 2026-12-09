/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/WeightedLatticeCount
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Weighted Lattice Count for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.MinkowskiSums
import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.WeightedHall

set_option autoImplicit false

open Finset MatrixEhrhartZeta ThawinrakCycles ThawinrakLatticeCount
open scoped BigOperators

namespace ThawinrakRegroup

section
variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]

omit [Fintype L] in
theorem neighbors_transpose_eq (N : L → Finset R) (J : Finset L) :
    neighbors (fun j i => j ∈ N i) J = J.biUnion N := by
  classical
  ext j
  simp [mem_biUnion]

omit [Fintype L] in
theorem demandHall_iff (N : L → Finset R) (k : L → ℕ) :
    DemandHall N k ↔ ∀ J : Finset L,
      (∑ l ∈ J, k l) ≤ (neighbors (fun j i => j ∈ N i) J).card := by
  simp only [DemandHall, neighbors_transpose_eq]

omit [Fintype R] in
noncomputable def capacityEquivWeightedHall (N : L → Finset R) (y : L → ℕ) :
    {x : R → ℕ // Capacity N y x} ≃ WeightedHall (fun i j => j ∈ N i) y :=
  Equiv.subtypeEquivRight fun x => by
    classical
    unfold Capacity
    have h (S : Finset R) : neighbors (fun i j => j ∈ N i) S =
        univ.filter (fun i => ∃ j ∈ S, j ∈ N i) := by
      ext i
      simp
    simp only [h]

noncomputable def hallDemandsEquivGrid (N : L → Finset R) :
    HallDemands (fun j i => j ∈ N i) ≃
      {k : Grid L (Fintype.card R) // DemandHall N (values k)} where
  toFun a :=
    let h := (demandHall_iff N a.val).mpr a.prop
    ⟨demandGrid N h, h⟩
  invFun k := ⟨values k.val, (demandHall_iff N _).mp k.prop⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (funext fun _ => Fin.ext rfl)

end

open Classical in
theorem postnikov13 : Postnikov13 := by
  intro L R _ _ _ _ N y
  let := fintypeHallDemands (fun (j : R) (i : L) => j ∈ N i)
  let f (k : Grid L (Fintype.card R)) := ∏ l, (y l).multichoose (k l)
  rw [Nat.card_congr (capacityEquivWeightedHall N y), weightedHall_card, multiSum]
  calc
    _ = ∑ k : {k : Grid L (Fintype.card R) // DemandHall N (values k)}, f k.val :=
      Fintype.sum_equiv (hallDemandsEquivGrid N) _ _ fun _ => rfl
    _ = _ := by
      rw [← Finset.sum_subtype (univ.filter (fun k : Grid L (Fintype.card R) =>
        DemandHall N (values k))) (by simp) f, sum_filter]

open D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup (ehrhart) in
theorem graphPolytope_eq13 {n : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (N : Fin n ⊕ A → Finset (Fin n)) (v : A → ℕ) (t : ℕ) :
    ehrhart (graphPolytope N v) t = multiSum N (dilatedWeights v t) :=
  (actual_ehrhart N v t).trans (postnikov13 N (dilatedWeights v t))

end ThawinrakRegroup
