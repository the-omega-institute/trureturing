/- GID: D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalThermalEnvelope
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/FockAttenuator/TidalThermalEnvelope
   mirror-E: none(waiver:information-registration-supplied-separately)
   anchors: []
   utility: none
   digest: The reciprocal tidal envelope has a unique maximizing hold at each fixed damping and a sharp uniform bound. -/

import D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalNoiseRatio
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

namespace D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalThermalEnvelope

open TidalNoiseRatio

noncomputable section

def envelope (a x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (-((1 - a) * x)) / (1 - Real.exp (-x))

private theorem scaled_ratio {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    ratio ((1 - a) * x) / (1 - a) ^ 2 =
      x ^ 2 * Real.exp (-((1 - a) * x)) / (1 - Real.exp (-((1 - a) * x))) := by
  have hscale : 0 < 1 - a := sub_pos.mpr ha
  have hu : 0 < (1 - a) * x := mul_pos hscale hx
  have he : 1 < Real.exp ((1 - a) * x) := Real.one_lt_exp_iff.mpr hu
  unfold ratio
  rw [Real.exp_neg]
  field_simp [hscale.ne', (sub_pos.mpr he).ne']

private theorem uniform_bound :
    ∃ r ∈ Ioo (1 : ℝ) 2,
      (∀ y > 0, 2 * (1 - Real.exp (-y)) = y ↔ y = r) ∧
      ∀ (a x : ℝ), 0 ≤ a → a < 1 → 0 < x →
        envelope a x ≤ ratio r / (1 - a) ^ 2 ∧
        (envelope a x = ratio r / (1 - a) ^ 2 ↔ a = 0 ∧ x = r) := by
  obtain ⟨r, hr, hroot, hmax⟩ := TidalNoiseRatio.classification
  refine ⟨r, hr, hroot, ?_⟩
  intro a x ha0 ha1 hx
  rcases eq_or_lt_of_le ha0 with ha0 | ha0
  · subst a
    have hzero : envelope 0 x = ratio x := by
      simpa [envelope] using (scaled_ratio (a := 0) zero_lt_one hx).symm
    simpa [hzero] using hmax x hx
  · let u : ℝ := (1 - a) * x
    have hsub : 0 < 1 - a := sub_pos.mpr ha1
    have hu : 0 < u := mul_pos hsub hx
    have hux : u < x := by
      dsimp [u]
      nlinarith [mul_pos ha0 hx]
    have hdenu : 0 < 1 - Real.exp (-u) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
    have hden : 1 - Real.exp (-u) < 1 - Real.exp (-x) := by
      exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hux)) 1
    have hnum : 0 < x ^ 2 * Real.exp (-u) :=
      mul_pos (sq_pos_of_pos hx) (Real.exp_pos _)
    have hlt : envelope a x < ratio r / (1 - a) ^ 2 := calc
      envelope a x < ratio u / (1 - a) ^ 2 := by
        rw [scaled_ratio ha1 hx]
        exact div_lt_div_of_pos_left hnum hdenu hden
      _ ≤ ratio r / (1 - a) ^ 2 :=
        div_le_div_of_nonneg_right (hmax u hu).1 (sq_nonneg _)
    exact ⟨hlt.le, ⟨fun he => (hlt.ne he).elim, fun he => (ha0.ne' he.1).elim⟩⟩


def holdSlope (x : ℝ) : ℝ := 2 / x - 1 / (Real.exp x - 1)

private theorem holdSlope_bounds {x : ℝ} (hx : 0 < x) :
    1 / x < holdSlope x ∧ holdSlope x < 2 / x := by
  have hd : x < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx.ne']
  have hn := one_div_lt_one_div_of_lt hx hd
  have hp : 0 < 1 / (Real.exp x - 1) := one_div_pos.mpr (hx.trans hd)
  constructor
  · unfold holdSlope
    rw [show (2 : ℝ) / x = 1 / x + 1 / x by ring]
    linarith
  · exact sub_lt_self _ hp

private theorem holdSlope_continuous : ContinuousOn holdSlope (Ioi 0) := by
  unfold holdSlope
  exact (continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx).sub
    (continuousOn_const.div (Real.continuous_exp.continuousOn.sub continuousOn_const)
      fun x hx => sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx).ne')

private theorem exists_stationary {b : ℝ} (hb : 0 < b) :
    ∃ t ∈ Ioo (1/b) (2/b), holdSlope t = b := by
  have lo_pos : 0 < 1 / b := one_div_pos.mpr hb
  have horder : (1 : ℝ) / b < 2 / b := by
    exact div_lt_div_of_pos_right (by norm_num) hb
  have hlow : b < holdSlope (1 / b) := by
    simpa using (holdSlope_bounds lo_pos).1
  have hhigh : holdSlope (2 / b) < b := by
    have h := (holdSlope_bounds (show 0 < 2 / b by positivity)).2
    convert h using 1
    field_simp
  have hc : ContinuousOn holdSlope (Icc (1/b) (2/b)) :=
    holdSlope_continuous.mono fun _ hx => lo_pos.trans_le hx.1
  obtain ⟨t, ht, htb⟩ := intermediate_value_Icc' horder.le hc ⟨hhigh.le, hlow.le⟩
  refine ⟨t, ⟨?_, ?_⟩, htb⟩
  · exact lt_of_le_of_ne ht.1 (fun h => hlow.ne' (h ▸ htb))
  · exact lt_of_le_of_ne ht.2 (fun h => hhigh.ne (h ▸ htb))

private theorem envelope_hasDerivAt (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (envelope a) (envelope a x * (holdSlope x - (1 - a))) x := by
  have hc := (hasDerivAt_id x).const_mul (-(1-a))
  have hce := (Real.hasDerivAt_exp (-(1-a)*x)).comp x hc
  have hne := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have hd : 0 < 1 - Real.exp (-x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have h := (((hasDerivAt_id x).pow 2).mul hce).div (hne.const_sub 1) hd.ne'
  convert h using 1
  · funext y
    simp [envelope, Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Function.comp_apply]
    ring_nf
  · simp only [envelope, holdSlope, Pi.pow_apply, Pi.mul_apply, Function.comp_apply, id_eq,
      Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, mul_one, neg_mul]
    rw [Real.exp_neg x]
    have he : Real.exp x - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
    field_simp [hx.ne', Real.exp_ne_zero, he]
    ring

private theorem envelope_pos (a : ℝ) {x : ℝ} (hx : 0 < x) : 0 < envelope a x :=
  div_pos (mul_pos (sq_pos_of_pos hx) (Real.exp_pos _))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)))

private theorem exponential_reciprocal_sq_lt {x : ℝ} (hx : 0 < x) :
    Real.exp x / (Real.exp x - 1) ^ 2 < 1 / x ^ 2 := by
  have hhalf : 0 < x / 2 := half_pos hx
  have hsinh : x / 2 < Real.sinh (x / 2) := Real.self_lt_sinh_iff.mpr hhalf
  have he : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hdouble : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add, add_halves]
  have hdiff : Real.exp (x / 2) * (2 * Real.sinh (x / 2)) = Real.exp x - 1 := by
    rw [Real.sinh_eq]
    calc
      Real.exp (x / 2) * (2 * ((Real.exp (x / 2) - Real.exp (-(x / 2))) / 2)) =
          Real.exp (x / 2) * Real.exp (x / 2) -
            Real.exp (x / 2) * Real.exp (-(x / 2)) := by ring
      _ = Real.exp x - 1 := by rw [hdouble, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlt : x * Real.exp (x / 2) < Real.exp x - 1 := by
    rw [← hdiff, mul_comm x]
    exact mul_lt_mul_of_pos_left (by linarith) he
  have hsmall : 0 < x * Real.exp (x / 2) := mul_pos hx he
  have hden : 0 < Real.exp x - 1 := hsmall.trans hlt
  have hsquares : (x * Real.exp (x / 2)) ^ 2 < (Real.exp x - 1) ^ 2 :=
    (sq_lt_sq₀ hsmall.le hden.le).mpr hlt
  apply (div_lt_div_iff₀ (sq_pos_of_pos hden) (sq_pos_of_pos hx)).mpr
  rw [mul_pow, pow_two (Real.exp (x / 2)), hdouble] at hsquares
  simpa [mul_comm] using hsquares

private theorem holdSlope_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt holdSlope (-(2 / x ^ 2) + Real.exp x / (Real.exp x - 1) ^ 2) x := by
  have hden : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  have h1 := (hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_id x) hx.ne'
  have h2 := (hasDerivAt_const x (1 : ℝ)).div ((Real.hasDerivAt_exp x).sub_const 1) hden
  convert h1.sub h2 using 1
  · rfl
  · simp [neg_div, sub_eq_add_neg]

private theorem holdSlope_deriv_lt {x : ℝ} (hx : 0 < x) :
    deriv holdSlope x < -(1 / x ^ 2) := by
  rw [(holdSlope_hasDerivAt hx).deriv]
  have h := exponential_reciprocal_sq_lt hx
  linarith [show (2 : ℝ) / x ^ 2 = 1 / x ^ 2 + 1 / x ^ 2 by ring]

private theorem holdSlope_strictAntiOn : StrictAntiOn holdSlope (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (holdSlope_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (holdSlope_deriv_lt hx).trans (neg_lt_zero.mpr (div_pos zero_lt_one (sq_pos_of_pos hx)))


private theorem optimum
    {a : ℝ} (ha : a < 1) :
    ∃ t ∈ Ioo (1 / (1-a)) (2 / (1-a)),
      (∀ x > 0, holdSlope x = 1-a ↔ x = t) ∧
      (∀ x > 0, envelope a x ≤ envelope a t ∧
        (envelope a x = envelope a t ↔ x = t)) := by
  have hanti := holdSlope_strictAntiOn
  have hb : 0 < 1-a := sub_pos.mpr ha
  obtain ⟨t, ht, heq⟩ := exists_stationary hb
  have htpos : 0 < t := (one_div_pos.mpr hb).trans ht.1
  refine ⟨t, ht, fun x hx => ⟨fun h => hanti.injOn hx htpos (h.trans heq.symm),
    fun h => h ▸ heq⟩, ?_⟩
  have hcont : ContinuousOn (envelope a) (Ioi 0) :=
    fun x hx => (envelope_hasDerivAt a hx).continuousAt.continuousWithinAt
  intro x hx
  by_cases hxt : x = t
  · simp [hxt]
  have hstrict : envelope a x < envelope a t := by
    rcases lt_or_gt_of_ne hxt with h | h
    · have hsub : Icc x t ⊆ Ioi 0 := fun _ hy => hx.trans_le hy.1
      have hm := strictMonoOn_of_deriv_pos (convex_Icc x t) (hcont.mono hsub)
        (fun y hy => by
          rw [interior_Icc] at hy
          have hypos := hx.trans hy.1
          rw [(envelope_hasDerivAt a hypos).deriv]
          exact mul_pos (envelope_pos a hypos) (sub_pos.mpr (heq ▸ hanti hypos htpos hy.2)))
      exact hm ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
    · have hsub : Icc t x ⊆ Ioi 0 := fun _ hy => htpos.trans_le hy.1
      have hm := strictAntiOn_of_deriv_neg (convex_Icc t x) (hcont.mono hsub)
        (fun y hy => by
          rw [interior_Icc] at hy
          have hypos := htpos.trans hy.1
          rw [(envelope_hasDerivAt a hypos).deriv]
          exact mul_neg_of_pos_of_neg (envelope_pos a hypos)
            (sub_neg.mpr (heq ▸ hanti htpos hypos hy.1)))
      exact hm ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
  exact ⟨hstrict.le, iff_of_false hstrict.ne hxt⟩

/-- The scaled bound is sharp uniformly, and fixed damping admits a unique maximizing hold. -/
theorem classification :
    (∃ r ∈ Ioo (1 : ℝ) 2,
      (∀ y > 0, 2 * (1 - Real.exp (-y)) = y ↔ y = r) ∧
      ∀ (a x : ℝ), 0 ≤ a → a < 1 → 0 < x →
        envelope a x ≤ ratio r / (1 - a) ^ 2 ∧
        (envelope a x = ratio r / (1 - a) ^ 2 ↔ a = 0 ∧ x = r)) ∧
    (∀ a : ℝ, a < 1 → ∃ t ∈ Ioo (1 / (1 - a)) (2 / (1 - a)),
      (∀ x > 0, holdSlope x = 1 - a ↔ x = t) ∧
      (∀ x > 0, envelope a x ≤ envelope a t ∧
        (envelope a x = envelope a t ↔ x = t))) :=
  ⟨uniform_bound, fun _ ha => optimum ha⟩

end

end D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalThermalEnvelope
