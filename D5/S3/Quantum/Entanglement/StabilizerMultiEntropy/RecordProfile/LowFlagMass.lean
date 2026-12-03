/- GID: D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/LowFlagMass
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/LowFlagMass
   mirror-E: none(waiver:symbolic-finite-character-transport)
   anchors: []
   utility: none
   digest: A total recorder budget bound from the nonconstant character coefficients. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Ribbon.LowFlagMass

open Finset

variable {V W F : Type*} [Fintype V] [Fintype W] [Fintype F]

omit [Fintype W] in
private theorem sq_sum_le (s : Finset W) (f : W → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f)

private theorem orthogonal_energy [DecidableEq V]
    (χ : W → V → ℝ)
    (hχ : ∀ v u, ∑ w, χ w v * χ w u = if v = u then (Fintype.card V : ℝ) else 0)
    (q : V → ℝ) :
    (∑ w, (∑ v, q v * χ w v)^2) = (Fintype.card V : ℝ) * ∑ v, (q v)^2 := by
  calc
    _ = ∑ w, ∑ v, ∑ u, (q v * q u) * (χ w v * χ w u) := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = ∑ v, ∑ u, ∑ w, (q v * q u) * (χ w v * χ w u) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      exact Finset.sum_comm
    _ = _ := by
      simp only [← Finset.mul_sum, hχ]
      simp [mul_ite, mul_assoc, mul_comm, pow_two, Finset.mul_sum]

/-- Squared absolute nonconstant mass of the full stochastic recording profile.
The coefficient of the constant character is not counted; its exact summed mass is
the number of labels. Orthogonality is the column form, so no chosen coordinates
on the labels or frequencies enter the bound. -/
theorem total_punctured_mass_sq_le
    [DecidableEq V] [DecidableEq W]
    (χ : W → V → ℝ) (dc : W)
    (hsize : Fintype.card W = Fintype.card V)
    (hconst : ∀ v, χ dc v = 1)
    (hχ : ∀ v u, ∑ w, χ w v * χ w u = if v = u then (Fintype.card V : ℝ) else 0)
    (q : F → V → ℝ)
    (h0 : ∀ f v, 0 ≤ q f v) (h1 : ∀ f v, q f v ≤ 1)
    (hs : ∀ v, ∑ f, q f v = 1) :
    (∑ f, ∑ w ∈ univ.erase dc, |∑ v, q f v * χ w v|)^2 ≤
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card F : ℝ) - 1) *
        (Fintype.card V : ℝ)^2 := by
  let N : ℝ := Fintype.card V
  let M : ℝ := Fintype.card F
  let s : Finset W := univ.erase dc
  let C (f : F) (w : W) : ℝ := ∑ v, q f v * χ w v
  let L (f : F) : ℝ := ∑ w ∈ s, |C f w|
  let E (f : F) : ℝ := ∑ w ∈ s, (C f w)^2
  change (∑ f, L f)^2 ≤ (N - 1) * (M - 1) * N^2
  have cardS : (s.card : ℝ) = N-1 := by
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨dc⟩
    simp [s, N, Finset.card_erase_of_mem (mem_univ dc), ← hsize,
      Nat.cast_sub (show 1 ≤ Fintype.card W by omega)]
  have nS : 0 ≤ N - 1 := by rw [← cardS]; positivity
  have nM : 0 ≤ M := by positivity
  have nN : 0 ≤ N := by positivity
  have mass : ∑ f, ∑ v, q f v = N := by
    rw [Finset.sum_comm]
    simp [hs, N]
  have dcMass (f) : C f dc = ∑ v, q f v := by simp [C,hconst]
  have dcAll : ∑ f, C f dc = N := by simpa only [dcMass] using mass
  have dcLow : N^2 ≤ M * ∑ f, (C f dc)^2 := by
    have h := sq_sum_le (univ : Finset F) (fun f => C f dc)
    simpa [dcAll, M] using h
  have localC (f) : (L f)^2 ≤ (N-1) * E f := by
    have h := sq_sum_le s (fun w => |C f w|)
    simpa [L, E, cardS, sq_abs] using h
  have totalL : (∑ f, L f)^2 ≤ M * ((N-1) * ∑ f, E f) := by
    calc
      _ ≤ M * ∑ f, (L f)^2 := by simpa [M] using sq_sum_le (univ : Finset F) L
      _ ≤ M * ((N-1) * ∑ f, E f) := by
        apply mul_le_mul_of_nonneg_left _ nM
        rw [Finset.mul_sum]
        exact sum_le_sum (fun f _ => localC f)
  have row (f) : E f + (C f dc)^2 = N * ∑ v, (q f v)^2 := by
    rw [← orthogonal_energy χ hχ (q f)]
    exact Finset.sum_erase_add _ _ (mem_univ dc)
  have eAll : (∑ f, E f) + (∑ f, (C f dc)^2) ≤ N^2 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [row]
    rw [← Finset.mul_sum, pow_two]
    apply mul_le_mul_of_nonneg_left _ nN
    rw [← mass]
    exact sum_le_sum (fun f _ => sum_le_sum (fun v _ => by
      nlinarith [mul_nonneg (h0 f v) (sub_nonneg.mpr (h1 f v))]))
  have eBound : M * (∑ f, E f) ≤ (M-1) * N^2 := by
    have hh := mul_le_mul_of_nonneg_left eAll nM
    rw [mul_add] at hh
    linarith
  refine totalL.trans ?_
  rw [← mul_assoc, mul_comm M (N-1), mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left eBound nS

end Ribbon.LowFlagMass

#print axioms Ribbon.LowFlagMass.total_punctured_mass_sq_le
