/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanMultipleGapCompensation
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanMultipleGapCompensation
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Sum]
   utility: none
   digest: Compensate the zero-depth resolvent for a finite family of shrinking gaps. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection
import Mathlib.Data.Nat.Choose.Sum

/-! The Taylor compensation has a positive expression in inverse powers. -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation

private def polynomial (n order : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range order, (-1 : ℝ)^j * ((n + j - 1).choose j : ℝ) * s^j

private def positiveTail (n r : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, ((n + r - 1 - j).choose r : ℝ) * v^(j + 1)

private theorem tail_recursion (n r : ℕ) {s v : ℝ} (hsv : s * v = 1 - v) :
    s * positiveTail n (r + 1) v + positiveTail n r v = ((n + r).choose (r + 1) : ℝ) := by
  let a : ℕ → ℝ := fun j => ((n + r - j).choose (r + 1) : ℝ)
  let f : ℕ → ℝ := fun j => a j * v^j
  calc
    _ = ∑ j ∈ Finset.range n, (f j - f (j + 1)) := by
      simp only [positiveTail, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn := Finset.mem_range.mp hj
      have hp : a j = ((n + r - 1 - j).choose r : ℝ) + a (j + 1) := by
        dsimp [a]
        have h₁ : n + r - j = (n + r - 1 - j) + 1 := by omega
        have h₂ : n + r - (j + 1) = n + r - 1 - j := by omega
        rw [h₂]
        nth_rw 1 [h₁]
        rw [Nat.choose_succ_succ', Nat.cast_add]
      have hindex : n + (r + 1) - 1 - j = n + r - j := by omega
      rw [hindex]
      change s * (a j * v^(j + 1)) + ((n + r - 1 - j).choose r : ℝ) * v^(j+1) = _
      rw [show ((n + r - 1 - j).choose r : ℝ) = a j - a (j + 1) by linarith]
      dsimp [f]
      rw [show s * (a j * v^(j + 1)) = s * v * (a j * v^j) by rw [pow_succ]; ring, hsv]
      rw [pow_succ]
      ring
    _ = f 0 - f n := Finset.sum_range_sub' f n
    _ = _ := by
      simp [f, a]

private theorem tail_base (n : ℕ) (s v : ℝ) (hsv : s * v = 1 - v) :
    v^n - polynomial n 1 s = (-1 : ℝ) * s * positiveTail n 0 v := by
  have h := geom_sum_mul v n
  have hT : positiveTail n 0 v = (∑ j ∈ Finset.range n, v^j) * v := by
    simp only [positiveTail, Nat.choose_zero_right, Nat.cast_one, one_mul, Finset.sum_mul, pow_succ]
  rw [hT]
  rw [polynomial, Finset.sum_range_one]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, neg_mul]
  rw [← h, show v - 1 = -(s * v) by linarith]
  ring

private theorem signed_tail_identity (n r : ℕ) {s v : ℝ} (hsv : s * v = 1 - v) :
    v^n - polynomial n (r + 1) s = (-1 : ℝ)^(r + 1) * s^(r + 1) * positiveTail n r v := by
  induction r with
  | zero =>
    simpa using tail_base n s v hsv
  | succ r ih =>
    have hP :
        polynomial n (r + 1 + 1) s = polynomial n (r + 1) s +
          (-1 : ℝ)^(r + 1) * ((n + r).choose (r + 1) : ℝ) * s^(r + 1) := by
      unfold polynomial
      rw [Finset.sum_range_succ, show n + (r + 1) - 1 = n + r by omega]
    rw [hP, ← sub_sub, ih, ← tail_recursion n r hsv, pow_succ (-1 : ℝ), pow_succ s]
    ring

open NymanZeroDepthResolventCorrection (profile profile_pow_integrable profile_moment)

private def nodeFactor {L : ℕ} (p : Fin L → ℝ) (u : ℝ) : ℝ :=
  ∏ i, u^2 / (u^2 + (p i)^2)

private theorem nodeFactor_mem {L : ℕ} (p : Fin L → ℝ) (u : ℝ) :
    nodeFactor p u ∈ Icc 0 1 := by
  have h0 (i : Fin L) : 0 ≤ u^2 / (u^2 + (p i)^2) := by positivity
  refine ⟨Finset.prod_nonneg (fun i _ => h0 i), Finset.prod_le_one₀ (fun i _ => h0 i) ?_⟩
  intro i _
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (p i)]) (by positivity)

private theorem nodeFactor_tendsto {L : ℕ} (p : ℝ → Fin L → ℝ)
    (hp : ∀ i, Tendsto (fun e => p e i) (𝓝[>] 0) (𝓝 0)) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun e => nodeFactor (p e) u) (𝓝[>] 0) (𝓝 1) := by
  have hu2 : u^2 ≠ 0 := pow_ne_zero _ hu.ne'
  have h (i : Fin L) : Tendsto (fun e => u^2 / (u^2 + (p e i)^2)) (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun e => u^2 / (u^2 + (p e i)^2)) (𝓝[>] 0)
        (𝓝 (u^2 / (u^2 + (0 : ℝ)^2))) :=
      (tendsto_const_nhds (x := u^2)).div
        ((tendsto_const_nhds (x := u^2)).add ((hp i).pow 2)) (by simpa using hu2)
    simpa [hu2] using ht
  simpa [nodeFactor] using
    (tendsto_finsetProd (a := fun _ => (1 : ℝ)) Finset.univ (fun i _ => h i))

private theorem positiveTail_integrable (n r : ℕ) :
    Integrable (fun u : ℝ => positiveTail n r (profile u)) := by
  unfold positiveTail
  exact integrable_finsetSum _ fun j _ => (profile_pow_integrable j).const_mul _

private theorem nodeTail_limit (n r : ℕ) (p : ℝ → Fin (r + 1) → ℝ)
    (hp : ∀ i, Tendsto (fun e => p e i) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => ∫ u in Ioi (0 : ℝ), nodeFactor (p e) u * positiveTail n r (profile u))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), positiveTail n r (profile u))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun u => positiveTail n r (profile u))
    ?_ ?_ (positiveTail_integrable n r).integrableOn ?_
  · refine Eventually.of_forall fun e => ?_
    have hm : Measurable (nodeFactor (p e)) := by
      unfold nodeFactor
      fun_prop
    exact hm.aestronglyMeasurable.mul (positiveTail_integrable n r).integrableOn.aestronglyMeasurable
  · refine Eventually.of_forall fun e => Eventually.of_forall fun u => ?_
    have htail : 0 ≤ positiveTail n r (profile u) := by
      unfold positiveTail profile
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nodeFactor_mem (p e) u).1 htail)]
    exact mul_le_of_le_one_left htail (nodeFactor_mem (p e) u).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa using (nodeFactor_tendsto p hp hu).mul_const (positiveTail n r (profile u))

private theorem positiveTail_moment (n r : ℕ) :
    (4 / Real.pi) * (∫ u : ℝ in Ioi 0, positiveTail n r (profile u)) =
      2 * ∑ j ∈ Finset.range n,
        ((n + r - 1 - j).choose r : ℝ) * ((Nat.centralBinom j : ℝ) / 4^j) := by
  unfold positiveTail
  rw [integral_finsetSum (Finset.range n) (fun j _ =>
    ((profile_pow_integrable j).const_mul _).integrableOn)]
  simp_rw [integral_const_mul, profile_moment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [Real.pi_ne_zero]
  ring

/-- The signed Taylor remainder times the product of the inverse gap quadratics. -/
def compensatedIntegrand (k r : ℕ) (p : Fin (r + 1) → ℝ) (u : ℝ) : ℝ :=
  (∏ i, (u^2 + (p i)^2)⁻¹) *
    ((-1 : ℝ)^(r + 1) * (profile u ^ (k + 3) - polynomial (k + 3) (r + 1) (u^2)))

private theorem compensated_integrand (k r : ℕ) (p : Fin (r + 1) → ℝ) (u : ℝ) :
    compensatedIntegrand k r p u = nodeFactor p u * positiveTail (k + 3) r (profile u) := by
  have hden : 1 + u^2 ≠ 0 := (show 0 < 1 + u^2 by positivity).ne'
  have hsv : u^2 * profile u = 1 - profile u := by
    unfold profile
    field_simp [hden]
    ring
  have hsign : (-1 : ℝ)^(r + 1) * (-1 : ℝ)^(r + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [compensatedIntegrand, signed_tail_identity (k + 3) r hsv, nodeFactor]
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← mul_assoc ((-1 : ℝ)^(r + 1)), ← mul_assoc ((-1 : ℝ)^(r + 1)), hsign]
  ring

/-- The signed Taylor compensation has a finite limit for any finite family of shrinking
gaps, with the order of compensation equal to the number of gaps. -/
theorem zero_depth_multiple_gap_compensation (k r : ℕ) :
    let A := compensatedIntegrand k r
    ∀ (p : ℝ → Fin (r + 1) → ℝ),
    (∀ i, Tendsto (fun e => p e i) (𝓝[>] 0) (𝓝 0)) →
    Tendsto (fun e => (4 / Real.pi) * ∫ u : ℝ in Ioi 0, A (p e) u)
      (𝓝[>] 0)
      (𝓝 (2 * ∑ j ∈ Finset.range (k + 3),
        ((k + 3 + r - 1 - j).choose r : ℝ) * ((Nat.centralBinom j : ℝ) / 4^j))) := by
  dsimp only
  intro p hp
  simp_rw [compensated_integrand]
  rw [← positiveTail_moment]
  exact (nodeTail_limit (k + 3) r p hp).const_mul _

end D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation
