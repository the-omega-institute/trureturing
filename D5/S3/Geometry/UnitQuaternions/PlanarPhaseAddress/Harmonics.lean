/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/Harmonics
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/Harmonics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five complex harmonic orders identify the ten angular label masses while four leave a nonzero signed kernel. -/

import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Matrix
open scoped BigOperators ComplexConjugate

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader

noncomputable section

def node (p : Phase) : ℂ := ⟨(phaseCoordinates p).1, (phaseCoordinates p).2⟩

private theorem node_injective : Function.Injective node := by
  intro a b e
  apply coordinates_distinct_and_unit.1
  apply Prod.ext
  · have h : ((phaseCoordinates a).1 : ℝ) = ((phaseCoordinates b).1 : ℝ) := congrArg Complex.re e
    exact_mod_cast h
  · have h : ((phaseCoordinates a).2 : ℝ) = ((phaseCoordinates b).2 : ℝ) := congrArg Complex.im e
    exact_mod_cast h

private theorem node_times_conj (p : Phase) : node p * conj (node p) = 1 := by
  rw [Complex.mul_conj]
  have square : Complex.normSq (node p) = 1 := by
    unfold Complex.normSq
    change ((phaseCoordinates p).1:ℝ) * ((phaseCoordinates p).1:ℝ) +
      ((phaseCoordinates p).2:ℝ) * ((phaseCoordinates p).2:ℝ) = 1
    have h := coordinates_distinct_and_unit.2 p
    exact_mod_cast (show (phaseCoordinates p).1*(phaseCoordinates p).1 +
        (phaseCoordinates p).2*(phaseCoordinates p).2=1 from by simpa [pow_two] using h)
  rw [square]
  rfl

theorem node_nonzero (p : Phase) : node p ≠ 0 := by
  intro zero
  have h := node_times_conj p
  simp [zero] at h

theorem node_inv (p : Phase) : (node p)⁻¹ = conj (node p) := by
  apply mul_left_cancel₀ (node_nonzero p)
  rw [mul_inv_cancel₀ (node_nonzero p), node_times_conj]

def moment (x : Phase → ℝ) (j : ℤ) : ℂ :=
  ∑ p : Phase, (x p : ℂ) * node p ^ j

theorem opposite_moment (x : Phase → ℝ) (j : ℕ) :
    moment x (- (j : ℤ)) = conj (moment x j) := by
  simp only [moment, zpow_neg, zpow_natCast, ← inv_pow, node_inv, map_sum, map_mul, map_pow,
    Complex.conj_ofReal]

private theorem zero_moments_to_five (x : Phase → ℝ) (hx : ∀ j : ℕ, j ≤ 5 → moment x j = 0) :
    x = 0 := by
  let w : Phase → ℂ := fun p => (x p : ℂ) * node p ^ (-4 : ℤ)
  have bound (n : Fin 10) : moment x ((n.val : ℤ) - 4) = 0 := by
    by_cases large : 4 ≤ n.val
    · have h : ((n.val : ℤ) - 4) = ((n.val - 4 : ℕ) : ℤ) := by omega
      rw [h]
      exact hx _ (by have := n.isLt; omega)
    · have h : ((n.val : ℤ) - 4) = -((4-n.val : ℕ) : ℤ) := by omega
      rw [h,opposite_moment,hx _ (by omega),map_zero]
  have sum (i : Fin 10) : (∑ j : Fin 10, w j * node j ^ (i : ℕ)) = 0 := by
    rw [← bound i]
    unfold moment
    apply Finset.sum_congr rfl
    intro j _
    simp only [w, mul_assoc, ← zpow_natCast, ← zpow_add₀ (node_nonzero j)]
    ring_nf
  have zero : w = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero node_injective sum
  funext p
  have e : (x p : ℂ) * node p ^ (-4 : ℤ) = 0 := congrFun zero p
  have xx := (mul_eq_zero.mp e).resolve_right (zpow_ne_zero _ (node_nonzero p))
  exact_mod_cast xx

theorem five_harmonics_identify (p q : Phase → ℝ)
    (same : ∀ j : ℕ, j ≤ 5 → moment p j = moment q j) : p = q := by
  apply sub_eq_zero.mp
  apply zero_moments_to_five
  intro j hj
  unfold moment
  simpa only [moment, Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using same j hj

private def fourLinear : (Phase → ℝ) →ₗ[ℝ] (ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)) where
  toFun x := (∑ p : Phase, x p,
    fun j => ∑ p : Phase, x p * (node p ^ (j.val+1)).re,
    fun j => ∑ p : Phase, x p * (node p ^ (j.val+1)).im)
  map_add' x y := by
    ext
    all_goals simp [Finset.sum_add_distrib, add_mul]
  map_smul' a x := by
    ext
    all_goals simp [Finset.mul_sum, mul_assoc]

private theorem fourLinear_zero_moments (x : Phase → ℝ) (h : fourLinear x = 0) :
    ∀ j : ℕ, j ≤ 4 → moment x j = 0 := by
  have total : ∑ p : Phase, x p = 0 := congrArg Prod.fst h
  intro j hj
  by_cases nonz : j = 0
  · subst j
    simp [moment]
    exact_mod_cast total
  · let i : Fin 4 := ⟨j-1, by omega⟩
    have i_eq : i.val+1 = j := by dsimp [i]; omega
    have re : ∑ p : Phase, x p * (node p ^ (i.val+1)).re = 0 :=
      congrFun (congrArg (fun p => p.2.1) h) i
    have im : ∑ p : Phase, x p * (node p ^ (i.val+1)).im = 0 :=
      congrFun (congrArg (fun p => p.2.2) h) i
    apply Complex.ext
    · rw [i_eq] at re
      simpa [moment, Complex.mul_re] using re
    · rw [i_eq] at im
      simpa [moment, Complex.mul_im] using im

theorem four_harmonics_have_nonzero_kernel :
    ∃ x : Phase → ℝ, x ≠ 0 ∧ ∀ j : ℕ, j ≤ 4 → moment x j = 0 := by
  have kernel : ∃ x : Phase → ℝ, x ≠ 0 ∧ fourLinear x = 0 := by
    by_contra! h
    have inj : Function.Injective fourLinear := by
      intro x y eq
      by_contra diff
      exact h (x-y) (sub_ne_zero.mpr diff) (by rw [map_sub,eq,sub_self])
    have dim := LinearMap.finrank_le_finrank_of_injective inj
    simp [Module.finrank_prod, Phase] at dim
  obtain ⟨x,hx,h⟩ := kernel
  exact ⟨x,hx,fourLinear_zero_moments x h⟩

end
end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability
