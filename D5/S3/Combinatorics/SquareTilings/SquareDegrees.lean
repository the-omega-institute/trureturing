/- GID: D5/S3/Combinatorics/SquareTilings/SquareDegrees
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop square degrees for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.Hamming.InducedSubcubes
import D5.S3.Combinatorics.SquareTilings.LayerPartition

/-! Develop square degrees for the enumeration of square tilings of the binary cube. -/

namespace GKW

open D5.S3.Combinatorics.Hamming
open scoped Classical

def gkwSquareFace {d : ℕ} (x : GKWPoint 2 d) (S : Finset (Fin d)) :
    Set (GKWPoint 2 d) := {y | ∀ i, i ∉ S → y i = x i}

theorem gkwSquareFace_injective {d : ℕ} (x : GKWPoint 2 d) :
    Function.Injective (gkwSquareFace x) := by
  have hIncl {S T : Finset (Fin d)} (h : gkwSquareFace x S ⊆ gkwSquareFace x T) :
      S ⊆ T := by
    intro i hi
    by_contra hiT
    let other : Fin 2 := if x i = 0 then 1 else 0
    have hne : other ≠ x i := by
      by_cases hzero : x i = 0 <;> simp [other, hzero, Ne.symm]
    let y := Function.update x i other
    have hy : y ∈ gkwSquareFace x S := by
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact hj hi
      simp [y, Function.update_of_ne hji]
    have heq : y i = x i := h hy i hiT
    exact hne (by simpa [y] using heq)
  intro S T h
  exact Finset.Subset.antisymm (hIncl h.subset) (hIncl h.symm.subset)

theorem gkw_isSquareFace_iff {d : ℕ} {x : GKWPoint 2 d} {B : Set (GKWPoint 2 d)} :
    gkwCube B 2 ∧ x ∈ B ↔ ∃ S : Finset (Fin d), S.card = 2 ∧ gkwSquareFace x S = B := by
  constructor
  · rintro ⟨⟨S, a, hcard, rfl⟩, hx⟩
    refine ⟨S, hcard, ?_⟩
    ext z
    change (∀ i, i ∉ S → z i = x i) ↔ (∀ i, i ∉ S → z i = a i)
    have hxa : ∀ i, i ∉ S → x i = a i := hx
    constructor
    · intro hz i hi
      exact (hz i hi).trans (hxa i hi)
    · intro hz i hi
      exact (hz i hi).trans (hxa i hi).symm
  · rintro ⟨S, hcard, rfl⟩
    exact ⟨⟨S, x, hcard, rfl⟩, fun _ _ => rfl⟩

theorem gkw_square_degree {d : ℕ} (x : GKWPoint 2 d) :
    {B | gkwCube B 2 ∧ x ∈ B}.ncard = d.choose 2 := by
  classical
  have hset : {B | gkwCube B 2 ∧ x ∈ B} =
      gkwSquareFace x '' ↑((Finset.univ : Finset (Fin d)).powersetCard 2) := by
    ext B
    simp [gkw_isSquareFace_iff, Finset.mem_powersetCard]
  rw [hset, Set.ncard_image_of_injective _ (gkwSquareFace_injective x),
    Set.ncard_coe_finset, Finset.card_powersetCard]
  simp

theorem gkw_square_codegree_le {d : ℕ} {x y : GKWPoint 2 d} (hne : x ≠ y) :
    {B | gkwCube B 2 ∧ x ∈ B ∧ y ∈ B}.ncard ≤ d - 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  let candidates := ((Finset.univ : Finset (Fin d)).powersetCard 2).filter (fun S => {i} ⊆ S)
  have hSub : {B | gkwCube B 2 ∧ x ∈ B ∧ y ∈ B} ⊆ gkwSquareFace x '' ↑candidates := by
    intro B hB
    obtain ⟨hCube, hx, hy⟩ := hB
    obtain ⟨S, hcard, rfl⟩ := gkw_isSquareFace_iff.mp ⟨hCube, hx⟩
    have hSi : i ∈ S := by
      by_contra h
      exact hi (hy i h).symm
    exact ⟨S, by simp [candidates, Finset.mem_powersetCard, hcard, hSi], rfl⟩
  apply (Set.ncard_le_ncard hSub).trans
  rw [Set.ncard_image_of_injective _ (gkwSquareFace_injective x), Set.ncard_coe_finset]
  have h := Finset.card_filter_powersetCard_subset ({i} : Finset (Fin d))
    (Finset.univ : Finset (Fin d)) 2 (Finset.subset_univ _) (by simp)
  simpa [candidates] using h.le


theorem gkwSquareFace_ncard {d : ℕ} (x : GKWPoint 2 d) (S : Finset (Fin d)) :
    (gkwSquareFace x S).ncard = 2 ^ S.card := by
  classical
  let b : Fin d → Bool := fun i => finTwoEquiv (x i)
  let e := (InducedSubcubes.coordinateIso S b rfl).toEquiv
  let conversion : gkwSquareFace x S ≃ InducedSubcubes.coordinateSet S b :=
    { toFun := fun y => ⟨fun i => finTwoEquiv (y.val i),
        fun i hi => congrArg finTwoEquiv (y.property i hi)⟩
      invFun := fun y => ⟨fun i => finTwoEquiv.symm (y.val i),
        fun i hi => by
          have h : y.val i = finTwoEquiv (x i) := y.property i hi
          change finTwoEquiv.symm (y.val i) = x i
          rw [h, Equiv.symm_apply_apply]⟩
      left_inv := fun y => Subtype.ext (funext fun i => finTwoEquiv.symm_apply_apply (y.val i))
      right_inv := fun y => Subtype.ext (funext fun i => finTwoEquiv.apply_symm_apply (y.val i)) }
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Fintype.card_congr (conversion.trans e.symm)]
  simp


theorem gkw_cube_square_ncard {d : ℕ} {B : Set (GKWPoint 2 d)} (h : gkwCube B 2) :
    B.ncard = 4 := by
  obtain ⟨S, a, hcard, rfl⟩ := h
  change (gkwSquareFace a S).ncard = 4
  rw [gkwSquareFace_ncard, hcard]
  decide

end GKW
