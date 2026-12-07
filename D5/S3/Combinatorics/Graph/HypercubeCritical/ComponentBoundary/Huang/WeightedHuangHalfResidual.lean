/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: A signed half-flip splits the shifted Huang kernel over a commutative ring. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang

/-! A signed half-flip gives a preimage under the shifted Huang operator.
The shift retains the full coefficient ring and works without division.
This gives a one-half test for the Huang eigenvalue equations used in
the cube problem of Hong–Wu–Xia, arXiv:2610.09483, Problem 2. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.WeightedHuangHalfResidual

open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open Q9IsotropicHuang (halfFlip weightedLinear weightedLinear_square
  weighted_halfFlip_anticommutator)
open private direction coordProjection coordProjection_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang

variable {R : Type*} [CommRing R]

local notation "End" => Module.End R (Q 9 → R)

private theorem shifted_mul_zero (w : Fin 9 → R) (s : R)
    (hw : ∑ j, w j ^ 2 = s ^ 2) :
    (weightedLinear w + s • (1 : End)) * (weightedLinear w - s • (1 : End)) = 0 := by
  calc
    _ = weightedLinear w * weightedLinear w - (s * s) • (1 : End) := by
      rw [add_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      abel
    _ = 0 := by rw [weightedLinear_square, hw, pow_two, sub_self]

/-- At a weight-one coordinate the signed half-flip is a section of the
negative shift on the kernel of the positive shift. -/
theorem shifted_halfFlip_preimage (w : Fin 9 → R) (s : R) (i : Fin 9) (hi : w i = 1)
    (r : Q 9 → R) (hr : (weightedLinear w + s • (1 : End)) r = 0) :
    (weightedLinear w - s • (1 : End)) (halfFlip i r) = r := by
  change weightedLinear w r + s • r = 0 at hr
  have hneg : weightedLinear w r = -(s • r) := eq_neg_of_add_eq_zero_left hr
  have h := congrArg (fun A : End => A r) (weighted_halfFlip_anticommutator w i)
  change weightedLinear w (halfFlip i r) + halfFlip i (weightedLinear w r) = w i • r at h
  rw [hneg, map_neg, map_smul, hi, one_smul] at h
  change weightedLinear w (halfFlip i r) - s • halfFlip i r = r
  simpa only [sub_eq_add_neg] using h

/-- Under the square condition, the negative shift has image equal to the
kernel of the positive shift, including in characteristic two. -/
theorem shifted_image_eq_kernel (w : Fin 9 → R) (s : R)
    (hw : ∑ j, w j ^ 2 = s ^ 2) (i : Fin 9) (hi : w i = 1) :
    Set.range (⇑(weightedLinear w - s • (1 : End))) =
      {r | (weightedLinear w + s • (1 : End)) r = 0} := by
  ext r
  change (∃ f, (weightedLinear w - s • (1 : End)) f = r) ↔
    (weightedLinear w + s • (1 : End)) r = 0
  constructor
  · rintro ⟨f, rfl⟩
    exact congrArg (fun A : End => A f) (shifted_mul_zero w s hw)
  · intro hr
    exact ⟨halfFlip i r, shifted_halfFlip_preimage w s i hi r hr⟩

/-- A shifted Huang residual vanishes if it vanishes on the upper half
at a weight-one coordinate. -/
theorem shifted_eq_zero_iff_coordinate_half (w : Fin 9 → R) (s : R)
    (hw : ∑ j, w j ^ 2 = s ^ 2) (i : Fin 9) (hi : w i = 1)
    (f : Q 9 → R) :
    (weightedLinear w - s • (1 : End)) f = 0 ↔
      ∀ x, x i = true → (weightedLinear w - s • (1 : End)) f x = 0 := by
  constructor
  · intro h x _
    rw [h, Pi.zero_apply]
  · intro h
    let r := (weightedLinear w - s • (1 : End)) f
    have hr : (weightedLinear w + s • (1 : End)) r = 0 :=
      congrArg (fun A : End => A f) (shifted_mul_zero w s hw)
    have hprojection : coordProjection i r = 0 := by
      funext x
      rw [coordProjection_apply]
      split
      · exact h x (by assumption)
      · rfl
    have hhalf : halfFlip i r = 0 := by
      change direction i (coordProjection i r) = 0
      rw [hprojection, map_zero]
    have he := shifted_halfFlip_preimage w s i hi r hr
    rw [hhalf, map_zero] at he
    exact he.symm

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.WeightedHuangHalfResidual
