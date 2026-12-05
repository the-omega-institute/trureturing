/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/SimplexCone
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup]
   utility: none
   digest: Lattice points in a simplicial cone decompose into a group representative and nonnegative integer coordinates. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup

noncomputable section
open Finset
open scoped BigOperators
namespace D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup

variable {d : ℕ}

abbrev Vertices (d : ℕ) := Fin (d + 1)
abbrev Lift (d : ℕ) := Matrix (Vertices d) (Vertices d) ℤ

def liftVertices (v : Vertices d → Fin d → ℤ) : Lift d :=
  fun i j => Fin.cases 1 (fun i => v j i) i

variable (A : Lift d) (hA : A.det ≠ 0)

def height (g : Group A) : ℕ :=
  (⌊∑ i, representative A g i⌋ : ℤ).toNat

theorem mulVec_zero (hrow : ∀ j, A 0 j = 1) (x : Vertices d → ℝ) :
    (realMatrix A).mulVec x 0 = ∑ j, x j := by
  simp [Matrix.mulVec, dotProduct, realMatrix, hrow]

theorem cast_height (hrow : ∀ j, A 0 j = 1) (g : Group A) :
    (height A g : ℝ) = ∑ i, representative A g i := by
  obtain ⟨z, hz⟩ := representative_integral A g
  have he : (z 0 : ℝ) = ∑ i, representative A g i :=
    (congrFun hz 0).trans (mulVec_zero A hrow _)
  have hn : 0 ≤ z 0 := by
    exact_mod_cast (show 0 ≤ (z 0 : ℝ) by
      rw [he]
      exact sum_nonneg fun i _ => (rep_mem _).1)
  rw [height, ← he, Int.floor_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hn]

@[simp] theorem height_zero : height A 0 = 0 := by
  simp [height, representative]

private theorem rep_add_neg (x : Circle) : rep x + rep (-x) = if x = 0 then 0 else 1 := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  · have hp : 0 < rep x := lt_of_le_of_ne (rep_mem x).1 (fun h =>
        hx (by simpa [← h] using (circle_rep x).symm))
    have hm : 1 - rep x ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (rep_mem x).2.le, by linarith⟩
    have he : ((1 - rep x : ℝ) : Circle) = -x := by
      rw [AddCircle.coe_sub, circle_rep, AddCircle.coe_period, zero_sub]
    rw [ite_eq_right hx, ← he, rep_unique hm]
    ring

theorem height_add_neg (hrow : ∀ j, A 0 j = 1) (g : Group A) :
    height A g + height A (-g) = Nat.card {i : Vertices d // coordinates A i g ≠ 0} := by
  classical
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add, cast_height A hrow, cast_height A hrow, ← sum_add_distrib]
  change (∑ i, (rep (coordinates A i g) + rep (coordinates A i (-g)))) = _
  simp only [map_neg, rep_add_neg]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : coordinates A i g = 0 <;> simp [hi]

/-- Integer points of the homogenized nonnegative cone. -/
def ConePoint :=
  {z : Vertices d → ℤ // ∀ i, 0 ≤ (realEquiv A hA).symm (castVector z) i}

private theorem castVector_add (z w : Vertices d → ℤ) :
    castVector (z + w) = castVector z + castVector w :=
  funext fun i => Int.cast_add (z i) (w i)

private theorem reconstruct_cast (g : Group A) (n : Vertices d → ℤ) :
    castVector ((parallelepipedEquiv A hA g).val + A.mulVec n) =
      realEquiv A hA (representative A g + castVector n) := by
  rw [castVector_add, map_add, realEquiv_apply A hA (representative A g),
     ← (representative_integral A g).choose_spec,
     realEquiv_apply A hA (castVector n), realMatrix_mulVec_cast]
  rfl

/-- The half-open representative and the nonnegative integral parts of its coefficients. -/
def splitCone : ConePoint A hA ≃ Group A × (Vertices d → ℕ) where
  toFun z :=
    let x := (realEquiv A hA).symm (castVector z.val)
    (⟨modOne x, by
      rw [AddMonoidHom.mem_ker, torusMap_modOne, ← realEquiv_apply A hA,
        LinearEquiv.apply_symm_apply]
      exact (modOne_zero_iff _).mpr ⟨z.val, rfl⟩⟩,
      fun i => ⌊x i⌋.toNat)
  invFun gn :=
    let p := (parallelepipedEquiv A hA gn.1).val
    let n : Vertices d → ℤ := fun i => gn.2 i
    ⟨p + A.mulVec n, by
      change ∀ i, 0 ≤ (realEquiv A hA).symm
        (castVector ((parallelepipedEquiv A hA gn.1).val + A.mulVec n)) i
      rw [reconstruct_cast A hA, LinearEquiv.symm_apply_apply]
      intro i
      exact add_nonneg (rep_mem _).1 (by change 0 ≤ (gn.2 i : ℝ); positivity)⟩
  left_inv z := by
    apply Subtype.ext
    let x := (realEquiv A hA).symm (castVector z.val)
    let g : Group A := ⟨modOne x, by
      rw [AddMonoidHom.mem_ker, torusMap_modOne, ← realEquiv_apply A hA]
      exact (modOne_zero_iff _).mpr ⟨z.val, (realEquiv A hA).apply_symm_apply _ |>.symm⟩⟩
    let n : Vertices d → ℤ := fun j => (⌊x j⌋.toNat : ℕ)
    suffices he : castVector ((parallelepipedEquiv A hA g).val + A.mulVec n) =
        castVector z.val by
      exact funext fun i => Int.cast_injective (α := ℝ) (congrFun he i)
    have hn : castVector n = fun j => (⌊x j⌋ : ℝ) := by
      funext j
      change ((↑(⌊x j⌋.toNat : ℤ) : ℝ)) = _
      rw [Int.toNat_of_nonneg (Int.floor_nonneg.mpr (z.property j))]
    have hr : representative A g + castVector n = x := by
      funext j
      change rep (x j : Circle) + castVector n j = x j
      rw [hn, rep_cast]
      exact Int.fract_add_floor _
    rw [reconstruct_cast A hA, hr]
    exact (realEquiv A hA).apply_symm_apply _
  right_inv gn := by
    let p := (parallelepipedEquiv A hA gn.1).val
    let n : Vertices d → ℤ := fun i => gn.2 i
    have he := reconstruct_cast A hA gn.1 n
    apply Prod.ext
    · apply Subtype.ext
      change modOne ((realEquiv A hA).symm (castVector (p + A.mulVec n))) = gn.1.val
      rw [he, LinearEquiv.symm_apply_apply, map_add,
        (modOne_zero_iff _).mpr ⟨n, rfl⟩, add_zero, modOne_representative]
    · funext i
      change ⌊(realEquiv A hA).symm (castVector (p + A.mulVec n)) i⌋.toNat = gn.2 i
      rw [he, LinearEquiv.symm_apply_apply, Pi.add_apply]
      change ⌊representative A gn.1 i + (gn.2 i : ℝ)⌋.toNat = gn.2 i
      rw [Int.floor_add_natCast, show ⌊representative A gn.1 i⌋ = 0 from
        Int.floor_eq_zero_iff.mpr (rep_mem _)]
      simp

theorem splitCone_height (hrow : ∀ j, A 0 j = 1) (z : ConePoint A hA) :
    z.val 0 = (height A (splitCone A hA z).1 : ℤ) +
      ((∑ i, (splitCone A hA z).2 i : ℕ) : ℤ) := by
  obtain ⟨gn, rfl⟩ := (splitCone A hA).symm.surjective z
  rw [Equiv.apply_symm_apply]
  apply Int.cast_injective (α := ℝ)
  let n : Vertices d → ℤ := fun i => gn.2 i
  change castVector ((parallelepipedEquiv A hA gn.1).val + A.mulVec n) 0 = _
  rw [reconstruct_cast A hA, realEquiv_apply, mulVec_zero A hrow]
  push_cast
  rw [cast_height A hrow]
  rw [show (fun i => (gn.2 i : ℝ)) = castVector n by funext i; simp [castVector, n]]
  simp [Pi.add_apply, sum_add_distrib]

end D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
