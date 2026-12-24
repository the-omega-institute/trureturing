/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureRate
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureRate
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Determine the one-sided curvature excess from one-sided power density limits. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffPowerRemainder
import Mathlib.Tactic.FieldSimp

open CostTransport.JointCappedZeroMoments Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem tendsto_scaled_inverse_density {ι : Type*} {l : Filter ι}
    {mass density : ι → ℝ} {e E D : ℝ} (he : e ≤ E) (hD : 0 < D)
    (massPos : ∀ᶠ t in l, 0 < mass t) (massZero : Tendsto mass l (𝓝 0))
    (rate : Tendsto (fun t => density t / mass t ^ e) l (𝓝 D)) :
    Tendsto (fun t => mass t ^ E / density t) l
      (𝓝 (if e = E then D⁻¹ else 0)) := by
  have inverse := rate.inv₀ hD.ne'
  by_cases same : e = E
  · subst E
    simpa only [ite_true, inv_div] using inverse
  · have hpos : 0 < E - e := sub_pos.mpr (lt_of_le_of_ne he same)
    rw [ite_eq_right same, ← zero_mul D⁻¹]
    apply ((massZero.rpow_const_nhds_zero hpos).mul inverse).congr'
    filter_upwards [massPos] with t ht
    rw [inv_div, ← mul_div_assoc, ← Real.rpow_add ht, sub_add_cancel]

private theorem tendsto_harmonic_transfer_div_mass_power {ι : Type*} {l : Filter ι}
    {mass left right : ι → ℝ} {eL eR AL AR : ℝ}
    (hAL : 0 < AL) (hAR : 0 < AR)
    (massPos : ∀ᶠ t in l, 0 < mass t)
    (leftPos : ∀ᶠ t in l, 0 < left t) (rightPos : ∀ᶠ t in l, 0 < right t)
    (massZero : Tendsto mass l (𝓝 0))
    (leftRate : Tendsto (fun t => left t / mass t ^ eL) l (𝓝 AL))
    (rightRate : Tendsto (fun t => right t / mass t ^ eR) l (𝓝 AR)) :
    let E := max eL eR
    let s := (if eL = E then AL⁻¹ else 0) + (if eR = E then AR⁻¹ else 0)
    Tendsto (fun t => (left t * right t / (left t + right t)) / mass t ^ E) l (𝓝 s⁻¹) := by
  let E := max eL eR
  let s := (if eL = E then AL⁻¹ else 0) + (if eR = E then AR⁻¹ else 0)
  have hs : 0 < s := by
    rcases le_total eL eR with h | h
    · simp only [s, E, max_eq_right h, ite_true]
      exact add_pos_of_nonneg_of_pos (by split_ifs <;> positivity) (inv_pos.mpr hAR)
    · simp only [s, E, max_eq_left h, ite_true]
      exact add_pos_of_pos_of_nonneg (inv_pos.mpr hAL) (by split_ifs <;> positivity)
  have hsum : Tendsto (fun t => mass t ^ E / left t + mass t ^ E / right t) l (𝓝 s) :=
    (tendsto_scaled_inverse_density (le_max_left eL eR) hAL massPos massZero leftRate).add
      (tendsto_scaled_inverse_density (le_max_right eL eR) hAR massPos massZero rightRate)
  apply (hsum.inv₀ hs.ne').congr'
  filter_upwards [massPos, leftPos, rightPos] with t hm hl hr
  have hpow : 0 < mass t ^ E := Real.rpow_pos_of_pos hm _
  have hsumPos : 0 < mass t ^ E / left t + mass t ^ E / right t :=
    add_pos (div_pos hpow hl) (div_pos hpow hr)
  field_simp [hl.ne', hr.ne', hpow.ne', (add_pos hl hr).ne', hsumPos.ne']
  ring

private theorem tendsto_density_div_mass_power {ι : Type*} {l : Filter ι}
    {mass length density : ι → ℝ} {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c)
    (massPos : ∀ᶠ t in l, 0 < mass t) (lengthPos : ∀ᶠ t in l, 0 < length t)
    (massRate : Tendsto (fun t => mass t / length t ^ p) l (𝓝 (c / p)))
    (densityRate : Tendsto (fun t => density t / length t ^ (p - 1)) l (𝓝 c)) :
    Tendsto (fun t => density t / mass t ^ (1 - p⁻¹)) l
      (𝓝 (p * (c / p) ^ p⁻¹)) := by
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hA : 0 < c / p := div_pos hc hp'
  have hlength := tendsto_length_div_mass_rpow hp' hA lengthPos massPos massRate
  have hcoef : c * ((c / p) ^ (-p⁻¹)) ^ (p - 1) = p * (c / p) ^ p⁻¹ := by
    rw [← Real.rpow_mul hA.le]
    have hprod : -p⁻¹ * (p - 1) = p⁻¹ - 1 := by
      rw [mul_sub, neg_mul, inv_mul_cancel₀ hp'.ne', mul_one]
      ring
    rw [hprod, sub_eq_add_neg, Real.rpow_add hA, Real.rpow_neg hA.le, Real.rpow_one]
    field_simp [hc.ne', hp'.ne']
  rw [← hcoef]
  apply (densityRate.mul (hlength.rpow_const (Or.inl (Real.rpow_pos_of_pos hA _).ne'))).congr'
  filter_upwards [massPos, lengthPos] with t hm hl
  have hprod : p⁻¹ * (p - 1) = 1 - p⁻¹ := by
    rw [mul_sub, inv_mul_cancel₀ hp'.ne', mul_one]
  rw [Real.div_rpow hl.le (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le, hprod]
  field_simp [Real.rpow_pos_of_pos hm, Real.rpow_pos_of_pos hl]

private theorem tendsto_transfer_div_displacement_power {ι : Type*} {l : Filter ι}
    {transfer mass displacement : ι → ℝ} {p A K : ℝ}
    (hp : 0 < p) (hA : 0 < A)
    (massPos : ∀ᶠ t in l, 0 < mass t)
    (displacementPos : ∀ᶠ t in l, 0 < displacement t)
    (massRate : Tendsto (fun t => mass t / displacement t ^ p) l (𝓝 A))
    (transferRate : Tendsto (fun t => transfer t / mass t ^ (1 - p⁻¹)) l (𝓝 K)) :
    Tendsto (fun t => transfer t / displacement t ^ (p - 1)) l
      (𝓝 (K * A ^ (1 - p⁻¹))) := by
  have hr := massRate.rpow_const (p := 1 - p⁻¹) (Or.inl hA.ne')
  apply (transferRate.mul hr).congr'
  filter_upwards [massPos, displacementPos] with t hm ht
  have he : p * (1 - p⁻¹) = p - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hp.ne']
  rw [Real.div_rpow hm.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le, he]
  field_simp [Real.rpow_pos_of_pos hm, Real.rpow_pos_of_pos ht]

private theorem tendsto_cutoff_harmonic_coefficient {ι : Type*} {l : Filter ι}
    {mass left right : ι → ℝ} {pL pR AL AR : ℝ}
    (hpL : 0 < pL) (hpR : 0 < pR) (hAL : 0 < AL) (hAR : 0 < AR)
    (massPos : ∀ᶠ t in l, 0 < mass t)
    (leftPos : ∀ᶠ t in l, 0 < left t) (rightPos : ∀ᶠ t in l, 0 < right t)
    (massZero : Tendsto mass l (𝓝 0))
    (leftRate : Tendsto (fun t => left t / mass t ^ (1 - pL⁻¹)) l (𝓝 (pL * AL ^ pL⁻¹)))
    (rightRate : Tendsto (fun t => right t / mass t ^ (1 - pR⁻¹)) l (𝓝 (pR * AR ^ pR⁻¹))) :
    let p := max pL pR
    let s := (if pL = p then AL ^ (-pL⁻¹) else 0) + (if pR = p then AR ^ (-pR⁻¹) else 0)
    Tendsto (fun t => (left t * right t / (left t + right t)) / mass t ^ (1 - p⁻¹))
      l (𝓝 (p / s)) := by
  let p := max pL pR
  let s := (if pL = p then AL ^ (-pL⁻¹) else 0) + (if pR = p then AR ^ (-pR⁻¹) else 0)
  have expo : max (1 - pL⁻¹) (1 - pR⁻¹) = 1 - p⁻¹ := by
    rcases le_total pL pR with h | h
    · rw [show p = pR from max_eq_right h]
      exact max_eq_right (sub_le_sub_left ((inv_le_inv₀ hpR hpL).mpr h) 1)
    · rw [show p = pL from max_eq_left h]
      exact max_eq_left (sub_le_sub_left ((inv_le_inv₀ hpL hpR).mpr h) 1)
  have term {a A : ℝ} (hA : 0 < A) :
      (if 1 - a⁻¹ = 1 - p⁻¹ then (a * A ^ a⁻¹)⁻¹ else 0) =
        (if a = p then A ^ (-a⁻¹) else 0) / p := by
    have cond : (1 - a⁻¹ = 1 - p⁻¹) ↔ a = p := by
      constructor
      · intro heq
        exact inv_injective (sub_right_inj.mp heq)
      · rintro rfl
        rfl
    by_cases h : a = p
    · subst a
      simp only [ite_true, mul_inv_rev, Real.rpow_neg hA.le, div_eq_mul_inv]
    · rw [ite_eq_right (mt cond.mp h), ite_eq_right h, zero_div]
  have h := tendsto_harmonic_transfer_div_mass_power
    (mul_pos hpL (Real.rpow_pos_of_pos hAL _)) (mul_pos hpR (Real.rpow_pos_of_pos hAR _))
    massPos leftPos rightPos massZero leftRate rightRate
  dsimp only at h
  simpa only [expo, term hAL, term hAR, ← add_div, inv_div, s] using h

private theorem cutoff_curvature_coefficient {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    p / s * (s ^ (-p)) ^ (1 - p⁻¹) = p * s ^ (-p) := by
  have he : -p * (1 - p⁻¹) = 1 - p := by
    rw [mul_sub, mul_one, neg_mul, mul_inv_cancel₀ hp.ne']
    ring
  rw [← Real.rpow_mul hs.le, he, sub_eq_add_neg, Real.rpow_add hs, Real.rpow_one]
  field_simp [hs.ne']

private theorem tendsto_cutoff_transfer_in_displacement {ι : Type*} {l : Filter ι}
    {mass displacement left right : ι → ℝ} {pL pR AL AR : ℝ}
    (hpL : 0 < pL) (hpR : 0 < pR) (hAL : 0 < AL) (hAR : 0 < AR)
    (massPos : ∀ᶠ t in l, 0 < mass t) (displacementPos : ∀ᶠ t in l, 0 < displacement t)
    (leftPos : ∀ᶠ t in l, 0 < left t) (rightPos : ∀ᶠ t in l, 0 < right t)
    (massZero : Tendsto mass l (𝓝 0))
    (leftRate : Tendsto (fun t => left t / mass t ^ (1 - pL⁻¹)) l (𝓝 (pL * AL ^ pL⁻¹)))
    (rightRate : Tendsto (fun t => right t / mass t ^ (1 - pR⁻¹)) l (𝓝 (pR * AR ^ pR⁻¹)))
    (massRate : let p := max pL pR
      let s := (if pL = p then AL ^ (-pL⁻¹) else 0) + (if pR = p then AR ^ (-pR⁻¹) else 0)
      Tendsto (fun t => mass t / displacement t ^ p) l (𝓝 (s ^ (-p)))) :
    let p := max pL pR
    let s := (if pL = p then AL ^ (-pL⁻¹) else 0) + (if pR = p then AR ^ (-pR⁻¹) else 0)
    Tendsto (fun t => (left t * right t / (left t + right t)) / displacement t ^ (p - 1))
      l (𝓝 (p * s ^ (-p))) := by
  let p := max pL pR
  let s := (if pL = p then AL ^ (-pL⁻¹) else 0) + (if pR = p then AR ^ (-pR⁻¹) else 0)
  have hp : 0 < p := hpL.trans_le (le_max_left _ _)
  have hs : 0 < s := by
    rcases le_total pL pR with h | h
    · simp only [s, p, max_eq_right h, ite_true]
      exact add_pos_of_nonneg_of_pos (by split_ifs <;> positivity) (Real.rpow_pos_of_pos hAR _)
    · simp only [s, p, max_eq_left h, ite_true]
      exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hAL _) (by split_ifs <;> positivity)
  have hTransfer := tendsto_cutoff_harmonic_coefficient hpL hpR hAL hAR massPos leftPos rightPos
    massZero leftRate rightRate
  have h := tendsto_transfer_div_displacement_power hp (Real.rpow_pos_of_pos hs _)
    massPos displacementPos massRate hTransfer
  change Tendsto _ _ (𝓝 (p / s * (s ^ (-p)) ^ (1 - p⁻¹))) at h
  rwa [cutoff_curvature_coefficient hp hs] at h

private theorem tendsto_curvature_of_qualifying_tails {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {r B p A : ℝ} {left right : ℝ → ℝ}
    (leftZero : Tendsto left (𝓝[>] (0 : ℝ)) (𝓝 (-1)))
    (rightZero : Tendsto right (𝓝[>] (0 : ℝ)) (𝓝 r))
    (qualified : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      -1 < left t ∧ left t < right t ∧ right t < 1 ∧ 0 < f (right t) ∧
      left t + right t = -((1 - r) - t) ∧
      (densityCap hf : Measure ℝ).real (Ico (-1) (left t) ∪ Ioc (right t) 1) = B)
    (rate : Tendsto (fun t => (f (left t) * f (right t) / (f (left t) + f (right t))) / t ^ (p - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (p * A))) :
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) (densityCap hf) B
    (∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (deriv H) ((1 - r) - t)) ∧
    Tendsto (fun t => (deriv (deriv H) ((1 - r) - t) - B / 2) / t ^ (p - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 ((r + 1) * p * A)) := by
  let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) (densityCap hf) B
  have hderiv : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt (deriv H)
      (B / 2 + (right t - left t) * f (left t) * f (right t) / (f (left t) + f (right t)))
      ((1 - r) - t) := by
    filter_upwards [qualified] with t ⟨hL, hLR, hR, hdensity, hsum, hB⟩
    obtain ⟨_, _, _, _, _, _, _, h⟩ := interiorCurvatureNonneg hf hn hL hLR hR hdensity hsum hB
    exact h
  refine ⟨hderiv.mono (fun _ h => h.differentiableAt), ?_⟩
  have hdist : Tendsto (fun t => right t - left t) (𝓝[>] (0 : ℝ)) (𝓝 (r + 1)) := by
    simpa only [sub_neg_eq_add] using rightZero.sub leftZero
  rw [mul_assoc]
  apply (hdist.mul rate).congr'
  filter_upwards [hderiv] with t ht
  rw [ht.deriv, add_sub_cancel_left, ← mul_div_assoc, ← mul_div_assoc]
  ring

private theorem quadratic_cutoff_boundary_curvature_power_global {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ t, 0 ≤ f t) {r pL pR cL cR : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hpL : 1 ≤ pL) (hpR : 1 ≤ pR) (hcL : 0 < cL) (hcR : 0 < cR)
    (leftRate : Tendsto (fun t : ℝ => f (-1 + t) / t ^ (pL - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cL))
    (rightRate : Tendsto (fun t : ℝ => f (r + t) / t ^ (pR - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cR)) :
    let B := ∫ x in r..(1 : ℝ), f x
    let b := 1 - r
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) (densityCap hf) B
    let p := max pL pR
    let s := (if pL = p then (cL / pL) ^ (-pL⁻¹) else 0) +
      (if pR = p then (cR / pR) ^ (-pR⁻¹) else 0)
    (∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (deriv H) (b - t)) ∧
      Tendsto (fun t : ℝ => (deriv (deriv H) (b - t) - B / 2) / t ^ (p - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 ((r + 1) * p * s ^ (-p))) := by
  let B := ∫ x in r..(1 : ℝ), f x
  let b := 1 - r
  let c := -1 + r
  let p := max pL pR
  let s := (if pL = p then (cL / pL) ^ (-pL⁻¹) else 0) +
    (if pR = p then (cR / pR) ^ (-pR⁻¹) else 0)
  have hc : c ∈ Ioo (-2 : ℝ) 2 := ⟨by dsimp [c]; linarith [hr.1], by dsimp [c]; linarith [hr.2]⟩
  obtain ⟨l₀, r₀, leftAt, rightAt, leftCont, rightCont, hsteps, hqual⟩ :=
    pairedClippedTailsNear hf hn hr hr.1 hc rfl (B := B) (by simp [B])
  let left := fun t : ℝ => l₀ (c + t) - (-1)
  let right := fun t : ℝ => r₀ (c + t) - r
  let F := fun t : ℝ => ∫ x in (-1 : ℝ)..(-1 + t), f x
  let G := fun t : ℝ => ∫ x in r..(r + t), f x
  have near : Tendsto (fun t : ℝ => c + t) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have ht : Tendsto (fun t : ℝ => c + t) (𝓝 0) (𝓝 (c + 0)) :=
      (continuous_const.add continuous_id).continuousAt
    rw [add_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hbalance : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ left t ∧ 0 ≤ right t ∧
      left t + right t = t ∧ F (left t) = G (right t) := by
    filter_upwards [near hqual, self_mem_nhdsWithin] with t ht (hp : 0 < t)
    obtain ⟨hl, hrr⟩ := hsteps (c + t)
    rw [add_sub_cancel_left, min_eq_left hp.le, max_eq_right hp.le] at hl hrr
    refine ⟨hl.1, hrr.1, ?_, ?_⟩
    · dsimp [left, right, c] at *
      linarith [ht.2.2.2.1]
    · have hl₀ : (-1 : ℝ) ≤ l₀ (c + t) := by linarith [hl.1]
      have ha : -1 + left t = l₀ (c + t) := by dsimp [left]; ring
      have hd : r + right t = r₀ (c + t) := by dsimp [right]; ring
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) r (r₀ (c + t)))
        (hf.intervalIntegrable (r₀ (c + t)) 1)
      have hm := ht.2.2.2.2
      rw [max_eq_right hl₀] at hm
      dsimp [F, G, B] at *
      rw [ha, hd]
      linarith
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => by
    apply ContinuousAt.comp (g := fun y => ∫ x in (-1 : ℝ)..y, f x)
    · exact (hf.integral_hasStrictDerivAt (-1) (-1 + t)).hasDerivAt.continuousAt
    · fun_prop
  have pLp : 0 < pL := by linarith
  have pRp : 0 < pR := by linarith
  have ⟨massPos, massRate⟩ := rateOfQualifiedCutoffs hF
    (show F 0 = 0 by simp [F]) (show G 0 = 0 by simp [G]) pLp pRp
    (div_pos hcL pLp) (div_pos hcR pRp)
    (primitivePowerRate hf hpL leftRate) (primitivePowerRate hf hpR rightRate) hbalance
  have leftPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < left t := by
    filter_upwards [hbalance, massPos] with t ht hm
    refine lt_of_le_of_ne ht.1 ?_
    intro he
    simp [← he, F] at hm
  have rightPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < right t := by
    filter_upwards [hbalance, massPos] with t ht hm
    refine lt_of_le_of_ne ht.2.1 ?_
    intro he
    rw [ht.2.2.2] at hm
    simp [← he, G] at hm
  have hLeft := tendsto_positive_part_of_sum leftPos
    (hbalance.mono fun _ h => by linarith [h.2.1, h.2.2.1])
  have hRight := tendsto_positive_part_of_sum rightPos
    (hbalance.mono fun _ h => by linarith [h.1, h.2.2.1])
  let mass := fun t => F (left t)
  have massZero : Tendsto mass (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hF0 : Tendsto F (𝓝 (0 : ℝ)) (𝓝 (F 0)) := hF.continuousAt
    have hcomp : Tendsto (F ∘ left) (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
      hF0.comp (hLeft.mono_right nhdsWithin_le_nhds)
    rwa [show F 0 = 0 by simp [F]] at hcomp
  have primL : Tendsto (fun t => mass t / left t ^ pL) (𝓝[>] (0 : ℝ)) (𝓝 (cL / pL)) :=
    (primitivePowerRate hf hpL leftRate).comp hLeft
  have primR : Tendsto (fun t => mass t / right t ^ pR) (𝓝[>] (0 : ℝ)) (𝓝 (cR / pR)) := by
    apply ((primitivePowerRate hf hpR rightRate).comp hRight).congr'
    filter_upwards [hbalance] with t ht
    change G (right t) / right t ^ pR = F (left t) / right t ^ pR
    rw [ht.2.2.2]
  have originL (t : ℝ) : -1 + left t = l₀ (c + t) := by dsimp [left]; ring
  have originR (t : ℝ) : r + right t = r₀ (c + t) := by dsimp [right]; ring
  have densityL : Tendsto (fun t => f (l₀ (c + t)) / left t ^ (pL - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cL) := by
    apply (leftRate.comp hLeft).congr'
    exact Eventually.of_forall (fun t => by simp only [Function.comp_apply, originL])
  have densityR : Tendsto (fun t => f (r₀ (c + t)) / right t ^ (pR - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cR) := by
    apply (rightRate.comp hRight).congr'
    exact Eventually.of_forall (fun t => by simp only [Function.comp_apply, originR])
  have fdL : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (l₀ (c + t)) := by
    filter_upwards [hLeft (primitive_positive_near_zero hcL leftRate)] with t ht
    exact originL t ▸ ht
  have fdR : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (r₀ (c + t)) := by
    filter_upwards [hRight (primitive_positive_near_zero hcR rightRate)] with t ht
    exact originR t ▸ ht
  have harmonicRate := tendsto_cutoff_transfer_in_displacement pLp pRp
    (div_pos hcL pLp) (div_pos hcR pRp) massPos self_mem_nhdsWithin fdL fdR massZero
    (tendsto_density_div_mass_power hpL hcL massPos leftPos primL densityL)
    (tendsto_density_div_mass_power hpR hcR massPos rightPos primR densityR) massRate
  have leftLimit : Tendsto (fun t => l₀ (c + t)) (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℝ)) := by
    have h := leftCont.tendsto.comp near
    rwa [leftAt] at h
  have rightLimit : Tendsto (fun t => r₀ (c + t)) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
    have h := rightCont.tendsto.comp near
    rwa [rightAt] at h
  apply tendsto_curvature_of_qualifying_tails hf hn leftLimit rightLimit ?_ harmonicRate
  filter_upwards [near hqual, leftPos, fdR] with t ⟨hR, hLR, _, hsum, hm⟩ hp hD
  dsimp only at hR hLR hsum hm
  have hL : (-1 : ℝ) < l₀ (c + t) := by rw [← originL]; linarith
  have hmass := (tail_readouts hf (fun x _ => hn x) hL.le hLR.le hR.2.le).1
  rw [max_eq_right hL.le] at hm
  refine ⟨hL, hLR, hR.2, hD, ?_, hmass.trans hm⟩
  rw [hsum]
  dsimp [c]
  ring

private theorem one_le_exponent_of_positive_density_rate {f : ℝ → ℝ}
    {a p c : ℝ} (hf : ContinuousAt f a) (hc : 0 < c)
    (rate : Tendsto (fun t : ℝ => f (a + t) / t ^ (p - 1)) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    1 ≤ p := by
  by_contra! h
  have ePos : 0 < 1 - p := sub_pos.mpr h
  have argNear : Tendsto (fun t : ℝ => a + t) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have z : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using z.const_add a
  have powerZero : Tendsto (fun t : ℝ => t ^ (1 - p)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero ePos
  have productZero := (hf.tendsto.comp argNear).mul powerZero
  have ratioZero : Tendsto (fun t : ℝ => f (a + t) / t ^ (p - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [mul_zero] at productZero
    apply productZero.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [show p - 1 = -(1 - p) by ring, Real.rpow_neg ht.le, div_inv_eq_mul]
    rfl
  exact hc.ne' (tendsto_nhds_unique rate ratioZero)

theorem quadratic_cutoff_boundary_curvature_power {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x) {C : FiniteMeasure ℝ}
    (hC : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {r B pL pR cL cR : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hB : (C : Measure ℝ).real (Ioc r 1) = B)
    (hcL : 0 < cL) (hcR : 0 < cR)
    (leftRate : Tendsto (fun t : ℝ => f (-1 + t) / t ^ (pL - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cL))
    (rightRate : Tendsto (fun t : ℝ => f (r + t) / t ^ (pR - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cR)) :
    let b := 1 - r
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
    let p := max pL pR
    let s := (if pL = p then (cL / pL) ^ (-pL⁻¹) else 0) +
      (if pR = p then (cR / pR) ^ (-pR⁻¹) else 0)
    (∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (deriv H) (b - t)) ∧
      Tendsto (fun t : ℝ => (deriv (deriv H) (b - t) - B / 2) / t ^ (p - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 ((r + 1) * p * s ^ (-p))) := by
  subst B
  let project : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  let g : ℝ → ℝ := fun x => f (project x)
  have hg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  have hgn (x : ℝ) : 0 ≤ g x := hn (project x) (project x).property
  have heq (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : g x = f x := by
    simp [g, project, projIcc_of_mem _ hx]
  have hcap : C = densityCap hg := by
    apply FiniteMeasure.toMeasure_injective
    rw [hC]
    change (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (f x)) =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (g x))
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    simp [heq x hx]
  have shiftRate {a q A : ℝ} (ha : a ∈ Ico (-1 : ℝ) 1)
      (rate : Tendsto (fun t : ℝ => f (a + t) / t ^ q) (𝓝[>] (0 : ℝ)) (𝓝 A)) :
      Tendsto (fun t : ℝ => g (a + t) / t ^ q) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    apply rate.congr'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha.2)] with t ht
    rw [heq _ ⟨by linarith [ha.1, ht.1], by linarith [ht.2]⟩]
  have hleft := shiftRate (a := -1) ⟨le_rfl, by norm_num⟩ leftRate
  have hright := shiftRate (a := r) ⟨hr.1.le, hr.2⟩ rightRate
  have readouts := tail_readouts hg (fun x _ => hgn x) (L := -1) (R := r) le_rfl hr.1.le hr.2.le
  simp only [Ico_self, empty_union, intervalIntegral.integral_same, zero_add] at readouts
  simp only [hcap, readouts.1]
  exact quadratic_cutoff_boundary_curvature_power_global hg hgn hr
    (one_le_exponent_of_positive_density_rate hg.continuousAt hcL hleft)
    (one_le_exponent_of_positive_density_rate hg.continuousAt hcR hright)
    hcL hcR hleft hright

end CostTransport.CutoffEnvelope
