/- GID: D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Partial sums of the character expansion of a cap of the three-sphere at its centre and at the antipode. -/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Real Finset Filter Topology

namespace D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence

/-- The coefficient of the character with index `n` in the expansion of the indicator of the cap of
angular radius `a`, for the density `(2 / π) * sin θ ^ 2` of the angle. -/
noncomputable def capCoeff (a : ℝ) (n : ℕ) : ℝ :=
  (2 / π) * ∫ θ in (0 : ℝ)..a, sin θ * sin ((n + 1) * θ)

/-- The partial sum up to index `N` at the centre, where the character with index `n` equals
`n + 1`. -/
noncomputable def centreSum (a : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range (N + 1), (n + 1) * capCoeff a n

private lemma integral_cos_nat_mul (a : ℝ) (k : ℕ) :
    (k : ℝ) * ∫ θ in (0 : ℝ)..a, cos (k * θ) = sin (k * a) := by
  rw [intervalIntegral.mul_integral_comp_mul_left, integral_cos]
  simp

private lemma capCoeff_eq (a : ℝ) (n : ℕ) :
    π * capCoeff a n =
      (∫ θ in (0 : ℝ)..a, cos (n * θ)) - ∫ θ in (0 : ℝ)..a, cos ((n + 2 : ℕ) * θ) := by
  have h : ∀ θ : ℝ, sin θ * sin ((n + 1) * θ) =
      (1 / 2) * (cos (n * θ) - cos ((n + 2 : ℕ) * θ)) := by
    intro θ
    rw [show (n : ℝ) * θ = (n + 1) * θ - θ by ring,
      show ((n + 2 : ℕ) : ℝ) * θ = (n + 1) * θ + θ by push_cast; ring, cos_sub, cos_add]
    ring
  rw [capCoeff, intervalIntegral.integral_congr fun θ _ => h θ,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
  · field_simp
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- `π` times the partial sum at the centre of the interval of length `2 * a` on the circle. -/
private noncomputable def flatSum (N : ℕ) (a : ℝ) : ℝ :=
  a + 2 * ∑ k ∈ range (N + 1), sin ((k + 1) * a) / (k + 1)

/-- The sum over the three-sphere telescopes to the sum over the circle and an oscillating term. -/
private lemma centreSum_closed (a : ℝ) (N : ℕ) :
    π * centreSum a N = flatSum N a - 2 * cos (a / 2) * sin ((N + 3 / 2) * a) -
      sin ((N + 1) * a) / (N + 1) + sin ((N + 2) * a) / (N + 2) := by
  have hI : ∀ k : ℕ, (∫ θ in (0 : ℝ)..a, cos ((k + 1 : ℕ) * θ)) =
      sin ((k + 1) * a) / (k + 1) := by
    intro k
    have h := integral_cos_nat_mul a (k + 1)
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [eq_div_iff hk, mul_comm]
    exact_mod_cast h
  have key : π * centreSum a N = flatSum N a - sin ((N + 1) * a) - sin ((N + 2) * a) -
      sin ((N + 1) * a) / (N + 1) + sin ((N + 2) * a) / (N + 2) := by
    induction N with
    | zero =>
      have h := capCoeff_eq a 0
      have h2 := hI 1
      simp only [Nat.cast_zero, zero_mul, cos_zero, intervalIntegral.integral_const, zero_add,
        smul_eq_mul, sub_zero, mul_one] at h
      norm_num at h2 h
      norm_num [centreSum, flatSum]
      rw [h, h2]
      ring
    | succ N ih =>
      have h := capCoeff_eq a (N + 1)
      have h1 := hI N
      have h2 := hI (N + 2)
      rw [centreSum, sum_range_succ, ← centreSum, mul_add, ih,
        show π * (((N + 1 : ℕ) + 1 : ℝ) * capCoeff a (N + 1)) =
          ((N : ℝ) + 2) * (π * capCoeff a (N + 1)) by push_cast; ring, h, h1,
        show N + 1 + 2 = N + 2 + 1 by ring, h2, flatSum, flatSum, sum_range_succ _ (N + 1)]
      push_cast
      rw [show (N : ℝ) + 2 + 1 = N + 3 by ring, show (N : ℝ) + 1 + 1 = N + 2 by ring,
        show (N : ℝ) + 1 + 2 = N + 3 by ring]
      field_simp
      ring
  have ht : sin ((N + 1) * a) + sin ((N + 2) * a) = 2 * cos (a / 2) * sin ((N + 3 / 2) * a) := by
    rw [show ((N : ℝ) + 1) * a = (N + 3 / 2) * a - a / 2 by ring,
      show ((N : ℝ) + 2) * a = (N + 3 / 2) * a + a / 2 by ring, sin_sub, sin_add]
    ring
  rw [key, ← ht]
  ring

private lemma hasDerivAt_flatSum (N : ℕ) {t : ℝ} (ht : sin (t / 2) ≠ 0) :
    HasDerivAt (flatSum N) (sin ((N + 3 / 2) * t) / sin (t / 2)) t := by
  have h1 : HasDerivAt (flatSum N) (1 + 2 * ∑ k ∈ range (N + 1), cos ((k + 1) * t)) t := by
    refine (hasDerivAt_id t).add (HasDerivAt.const_mul 2 (HasDerivAt.fun_sum fun k _ => ?_))
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have h := (((hasDerivAt_id t).const_mul ((k : ℝ) + 1)).sin).div_const ((k : ℝ) + 1)
    refine h.congr_deriv ?_
    rw [id_eq, mul_one, mul_div_cancel_right₀ _ hk]
  convert h1 using 1
  rw [div_eq_iff ht]
  have h := sin_mul_sum_cos (N + 1) t t
  have e : ∑ k ∈ range (N + 1), cos ((k + 1) * t) = ∑ k ∈ range (N + 1), cos (t * k + t) :=
    sum_congr rfl fun k _ => by ring_nf
  rw [e, add_mul _ _ (sin (t / 2)), one_mul, mul_assoc, mul_comm (∑ _ ∈ _, _), h, ← mul_assoc,
    two_mul_sin_mul_cos]
  push_cast
  rw [show ((N : ℝ) + 1) * t / 2 - ((N + 1 - 1) * t / 2 + t) = -(t / 2) by ring, sin_neg,
    show ((N : ℝ) + 1) * t / 2 + ((N + 1 - 1) * t / 2 + t) = (N + 3 / 2) * t by ring]
  ring

/-- The value at `a` of the partial sums of the jump function. The derivative is a Dirichlet
kernel, and a monotone comparison on the interval from `a` to `π` gives the bound. -/
private lemma abs_flatSum_sub_pi_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ π) (N : ℕ) :
    |flatSum N a - π| ≤ 2 / sin (a / 2) / (N + 1) := by
  set m : ℝ := N + 3 / 2 with hm
  have hm0 : 0 < m := by positivity
  have hs : ∀ t ∈ Set.Icc a π, 0 < sin (t / 2) := fun t ht =>
    sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos])
  -- `flatSum + cos (m t) / (m sin (t / 2))` has derivative `cos (m t) * (1 / (m sin (t / 2)))'`
  let g : ℝ → ℝ := fun t => 1 / (m * sin (t / 2))
  let G : ℝ → ℝ := fun t => flatSum N t + cos (m * t) * g t
  have hg : ∀ t ∈ Set.Icc a π, HasDerivAt g (-(cos (t / 2) / (2 * m * sin (t / 2) ^ 2))) t := by
    intro t ht
    have h0 := (hs t ht).ne'
    have h := ((((hasDerivAt_id t).div_const 2).sin).const_mul m).fun_inv (mul_ne_zero hm0.ne' h0)
    simp only [id] at h
    have e : g = fun t => (m * sin (t / 2))⁻¹ := funext fun t => one_div _
    rw [e]
    convert h using 1
    field_simp
  have hG : ∀ t ∈ Set.Icc a π,
      HasDerivAt G (cos (m * t) * -(cos (t / 2) / (2 * m * sin (t / 2) ^ 2))) t := by
    intro t ht
    have h0 := (hs t ht).ne'
    have h := (hasDerivAt_flatSum N h0).add
      ((((hasDerivAt_id t).const_mul m).cos).mul (hg t ht))
    refine h.congr_deriv ?_
    simp only [id, g, ← hm]
    field_simp
    ring
  have hq : ∀ t ∈ Set.Icc a π, 0 ≤ cos (t / 2) / (2 * m * sin (t / 2) ^ 2) := fun t ht =>
    div_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1, pi_pos])
      (by linarith [ht.2])) (by positivity)
  have hsub : interior (Set.Icc a π) ⊆ Set.Icc a π := interior_subset
  have ha1 : a ∈ Set.Icc a π := ⟨le_rfl, ha'⟩
  have hp1 : π ∈ Set.Icc a π := ⟨ha', le_rfl⟩
  have h1 : AntitoneOn (fun t => G t + g t) (Set.Icc a π) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a π)
      (fun t ht => ((hG t ht).add (hg t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hG t (hsub ht)).add (hg t (hsub ht))).hasDerivWithinAt) fun t ht => ?_
    nlinarith [hq t (hsub ht), neg_one_le_cos (m * t)]
  have h2 : MonotoneOn (fun t => G t - g t) (Set.Icc a π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a π)
      (fun t ht => ((hG t ht).sub (hg t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hG t (hsub ht)).sub (hg t (hsub ht))).hasDerivWithinAt) fun t ht => ?_
    nlinarith [hq t (hsub ht), cos_le_one (m * t)]
  have hGpi : G π = π := by
    have hc : cos (m * π) = 0 := by
      rw [cos_eq_zero_iff]
      exact ⟨N + 1, by rw [hm]; push_cast; ring⟩
    have hz : ∀ k : ℕ, sin (((k : ℝ) + 1) * π) = 0 := fun k => by
      exact_mod_cast sin_nat_mul_pi (k + 1)
    simp [G, flatSum, hc, hz]
  have e1 := h1 ha1 hp1 ha'
  have e2 := h2 ha1 hp1 ha'
  simp only [hGpi] at e1 e2
  have hgp : 0 < g π := one_div_pos.2 (mul_pos hm0 (hs π hp1))
  have hga : 0 < g a := one_div_pos.2 (mul_pos hm0 (hs a ha1))
  have hc := abs_le.1 (abs_cos_le_one (m * a))
  have hb : 2 * g a ≤ 2 / sin (a / 2) / (N + 1) := by
    have : 2 * g a = 2 / sin (a / 2) / m := by simp only [g]; field_simp
    rw [this]
    have := hs a ha1
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [hm]; linarith)
  simp only [G] at e1 e2
  rw [abs_le]
  constructor <;> nlinarith [hc.1, hc.2]

/-- The partial sums at the centre follow the oscillation
`1 - (2 / π) * cos (a / 2) * sin ((N + 3 / 2) * a)` up to an explicit error of order `1 / N`. -/
theorem centreSum_asymptotic {a : ℝ} (ha : 0 < a) (ha' : a ≤ π) (N : ℕ) :
    |centreSum a N - (1 - (2 / π) * cos (a / 2) * sin ((N + 3 / 2) * a))| ≤
      (2 + 2 / sin (a / 2)) / (π * (N + 1)) := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hF := abs_le.1 (abs_flatSum_sub_pi_le ha ha' N)
  have hs1 : |sin (((N : ℝ) + 1) * a) / (N + 1)| ≤ 1 / (N + 1) := by
    rw [abs_div, abs_of_pos hN]
    gcongr
    exact abs_sin_le_one _
  have hs2 : |sin (((N : ℝ) + 2) * a) / (N + 2)| ≤ 1 / (N + 1) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < N + 2)]
    exact div_le_div₀ zero_le_one (abs_sin_le_one _) hN (by linarith)
  have h1 := abs_le.1 hs1
  have h2 := abs_le.1 hs2
  have e : centreSum a N - (1 - (2 / π) * cos (a / 2) * sin ((N + 3 / 2) * a)) =
      (flatSum N a - π - sin ((N + 1) * a) / (N + 1) + sin ((N + 2) * a) / (N + 2)) / π := by
    rw [eq_div_iff pi_ne_zero]
    have h := centreSum_closed a N
    field_simp at h ⊢
    linarith
  have e' : (2 + 2 / sin (a / 2)) / (π * (N + 1)) =
      (2 / sin (a / 2) / (N + 1) + 1 / (N + 1) + 1 / (N + 1)) / π := by
    field_simp
    ring
  rw [e, e', abs_div, abs_of_pos pi_pos]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) pi_pos.le <;>
    linarith [h1.1, h1.2, h2.1, h2.2, hF.1, hF.2]

/-- The partial sums at the centre of a proper cap do not converge. -/
theorem centreSum_not_tendsto {a : ℝ} (ha : 0 < a) (ha' : a < π) :
    ¬ ∃ L, Tendsto (centreSum a) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hA : 0 < (2 / π) * cos (a / 2) :=
    mul_pos (div_pos two_pos pi_pos) (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩)
  have herr : Tendsto (fun N : ℕ => (2 + 2 / sin (a / 2)) / (π * ((N : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ((2 + 2 / sin (a / 2)) / π)
    rw [mul_zero] at h
    refine h.congr fun N => ?_
    rw [div_mul_div_comm, mul_one]
  have h0 := squeeze_zero_norm (f := fun N : ℕ => centreSum a N -
    (1 - (2 / π) * cos (a / 2) * sin ((N + 3 / 2) * a))) (fun N => centreSum_asymptotic ha ha'.le N) herr
  have hv : ∃ l, Tendsto (fun N : ℕ => sin (((N : ℝ) + 3 / 2) * a)) atTop (𝓝 l) := by
    refine ⟨_, (((h0.sub hL).add_const 1).div_const ((2 / π) * cos (a / 2))).congr fun N => ?_⟩
    rw [div_eq_iff hA.ne']
    ring
  obtain ⟨l, hv⟩ := hv
  have hv1 := (tendsto_add_atTop_iff_nat 1).2 hv
  have hv2 := (tendsto_add_atTop_iff_nat 2).2 hv
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha ha'
  -- the recurrence forces the limit of the sines to be zero
  have hrec : l + l = 2 * cos a * l := by
    refine tendsto_nhds_unique (hv2.add hv) ((hv1.const_mul (2 * cos a)).congr fun N => ?_)
    push_cast
    rw [show ((N : ℝ) + 2 + 3 / 2) * a = (N + 1 + 3 / 2) * a + a by ring,
      show ((N : ℝ) + 3 / 2) * a = (N + 1 + 3 / 2) * a - a by ring, sin_add, sin_sub]
    ring
  have hl : l = 0 := by
    have hc : cos a < 1 := by nlinarith [sin_sq_add_cos_sq a, cos_le_one a]
    have : (1 - cos a) * l = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  -- and then the cosines tend to zero as well
  have hw : Tendsto (fun N : ℕ => cos (((N : ℝ) + 3 / 2) * a)) atTop (𝓝 0) := by
    have h := (hv1.sub (hv.mul_const (cos a))).div_const (sin a)
    rw [hl, zero_mul, sub_zero, zero_div] at h
    refine h.congr fun N => ?_
    push_cast
    rw [div_eq_iff hsa.ne', show ((N : ℝ) + 1 + 3 / 2) * a = (N + 3 / 2) * a + a by ring, sin_add]
    ring
  have h1 := (hv.pow 2).add (hw.pow 2)
  simp only [sin_sq_add_cos_sq, hl] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

/-- At the antipode, where the character with index `n` equals `(-1) ^ n * (n + 1)`, the partial
sum is one minus the partial sum at the centre of the complementary cap. -/
theorem antipodeSum_eq (a : ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * (n + 1) * capCoeff a n = 1 - centreSum (π - a) N := by
  have hr : ∀ k : ℕ, (∫ θ in (0 : ℝ)..(π - a), cos ((k + 1 : ℕ) * θ)) =
      (-1) ^ k * ∫ θ in (0 : ℝ)..a, cos ((k + 1 : ℕ) * θ) := by
    intro k
    have h1 := integral_cos_nat_mul (π - a) (k + 1)
    have h2 := integral_cos_nat_mul a (k + 1)
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine mul_left_cancel₀ hk ?_
    rw [h1, mul_left_comm, h2, mul_sub, sin_nat_mul_pi_sub, pow_succ]
    ring
  have hc : ∀ n : ℕ, (-1 : ℝ) ^ n * capCoeff a n + capCoeff (π - a) n =
      if n = 0 then 1 else 0 := by
    intro n
    refine mul_left_cancel₀ pi_ne_zero ?_
    rw [mul_add, mul_left_comm, capCoeff_eq, capCoeff_eq]
    cases n with
    | zero =>
      rw [hr 1]
      simp
    | succ k =>
      rw [hr k, show k + 1 + 2 = k + 2 + 1 by ring, hr (k + 2), ite_eq_right k.succ_ne_zero]
      ring
  rw [centreSum, eq_sub_iff_add_eq, ← sum_add_distrib]
  have : ∀ n ∈ range (N + 1), (-1 : ℝ) ^ n * (n + 1) * capCoeff a n +
      (n + 1) * capCoeff (π - a) n = if n = 0 then 1 else 0 := by
    intro n _
    rw [show (-1 : ℝ) ^ n * (n + 1) * capCoeff a n + (n + 1) * capCoeff (π - a) n =
      (n + 1) * ((-1 : ℝ) ^ n * capCoeff a n + capCoeff (π - a) n) by ring, hc]
    split_ifs with h
    · simp [h]
    · simp
  rw [sum_congr rfl this]
  simp

end D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence
