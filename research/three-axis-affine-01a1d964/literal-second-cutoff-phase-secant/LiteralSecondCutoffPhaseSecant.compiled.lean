import D5.S3.Arith.Robin.PriceRecord.ActualTwoFourCutoffCurvature

/-! Secants of the actual second-layer cutoff phase.

The root identity comes from `ActualTwoFourCutoffCurvature.actual_root_equation`
and the exact `HigherLayerLogSlope.gain` at layer two. The offset limit comes
from `FixedLayerRootAsymptotic.fixed_layer_root_offset_tendsto`. The two
applications of the mean value theorem vary one argument of the residual at a
time, with the other argument held fixed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.LiteralSecondCutoffPhaseSecant

open Real Filter
open scoped Topology
open D5.S3.Arith.GoldenResource.ActualReserve.HarmonicReference
open D5.S3.Arith.Robin.PriceRecord.ActualTwoFourCutoffCurvature
open D5.S3.Arith.Robin.PriceRecord.FixedLayerRootAsymptotic
open D5.S3.Arith.Robin.PriceRecord.HigherLayerClampedCutoff
open D5.S3.Arith.Robin.PriceRecord.HigherLayerLogSlope

def secondOffset (L : ℝ) : ℝ := d 2 (exp L)

def secondPhase (L : ℝ) : ℝ := L / secondOffset L

private theorem log_two_pos : 0 < log (2 : ℝ) := log_pos (by norm_num)

private def logQuotient (x : ℝ) : ℝ := log (1 + x) / x

private def logQuotientDeriv (x : ℝ) : ℝ :=
  (x / (1 + x) - log (1 + x)) / x ^ 2

private theorem logQuotient_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt logQuotient (logQuotientDeriv x) x := by
  have hden : 0 < 1 + x := by positivity
  have hlog : HasDerivAt (fun y : ℝ => log (1 + y)) (1 / (1 + x)) x := by
    simpa only [id_eq, one_div, mul_one, one_mul] using
      ((hasDerivAt_id x).const_add 1).log hden.ne'
  convert hlog.fun_div (hasDerivAt_id x) hx.ne' using 1
  · funext y
    rfl
  · simp only [logQuotientDeriv, id_eq, mul_one]
    ring

private theorem logQuotient_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ logQuotient x ∧ logQuotient x ≤ 1 ∧
      -1 ≤ logQuotientDeriv x ∧ logQuotientDeriv x ≤ 0 := by
  have hden : 0 < 1 + x := by positivity
  have hcancel : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [hden.ne'] <;> ring
  have hlower : x / (1 + x) ≤ log (1 + x) := by
    rw [← hcancel]
    exact one_sub_inv_le_log_of_pos hden
  have hupper : log (1 + x) ≤ x := by
    simpa only [add_sub_cancel_left] using log_le_sub_one_of_pos hden
  have hgap : x - x ^ 2 ≤ x / (1 + x) := by
    have he : x - x / (1 + x) = x ^ 2 / (1 + x) := by
      field_simp [hden.ne'] <;> ring
    have hle := div_le_self (sq_nonneg x) (show 1 ≤ 1 + x by linarith)
    linarith only [he, hle]
  refine ⟨div_nonneg ((div_pos hx hden).le.trans hlower) hx.le, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ hx).2 (by simpa only [one_mul] using hupper)
  · exact (le_div_iff₀ (sq_pos_of_pos hx)).2 (by
      linarith only [hgap, hupper])
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlower) (sq_nonneg x)

private def gainArgument (p : ℝ) : ℝ := p ^ 2 / (1 + p)

private def gainArgumentDeriv (p : ℝ) : ℝ := (2 * p + p ^ 2) / (1 + p) ^ 2

/-- For positive `p` this is the exact gain at `p⁻¹`, multiplied by `p⁻¹ ^ 2`. -/
def normalizedSecondGain (p : ℝ) : ℝ := logQuotient (gainArgument p) / (1 + p)

private def normalizedSecondGainDeriv (p : ℝ) : ℝ :=
  logQuotientDeriv (gainArgument p) * gainArgumentDeriv p / (1 + p) -
    logQuotient (gainArgument p) / (1 + p) ^ 2

theorem normalizedSecondGain_eq {p : ℝ} (hp : 0 < p) :
    normalizedSecondGain p = log (1 + p ^ 2 / (1 + p)) / p ^ 2 := by
  have hden : 0 < 1 + p := by positivity
  unfold normalizedSecondGain logQuotient gainArgument
  rw [div_div, div_mul_cancel₀ _ hden.ne']

theorem normalizedSecondGain_hasDerivAt_bounded {p : ℝ} (hp : 0 < p) :
    ∃ D : ℝ, HasDerivAt normalizedSecondGain D p ∧ -2 ≤ D ∧ D ≤ 0 := by
  have hden : 0 < 1 + p := by positivity
  have hz : 0 < gainArgument p := div_pos (sq_pos_of_pos hp) hden
  have harg : HasDerivAt gainArgument (gainArgumentDeriv p) p := by
    convert ((hasDerivAt_id p).pow 2).fun_div
      ((hasDerivAt_id p).const_add 1) hden.ne' using 1
    · funext y
      rfl
    · simp only [gainArgumentDeriv, id_eq, Nat.cast_ofNat, Pi.pow_apply, mul_one]
      field_simp [hden.ne'] <;> ring
  have hnorm : HasDerivAt normalizedSecondGain (normalizedSecondGainDeriv p) p := by
    have hh := ((logQuotient_hasDerivAt hz).comp p harg).fun_div
      ((hasDerivAt_id p).const_add 1) hden.ne'
    convert hh using 1
    · funext y
      rfl
    · simp only [normalizedSecondGainDeriv, id_eq, Function.comp_def, mul_one]
      field_simp [hden.ne'] <;> ring
  obtain ⟨hq0, hq1, hdlo, hdhi⟩ := logQuotient_bounds hz
  have ha0 : 0 ≤ gainArgumentDeriv p := by unfold gainArgumentDeriv; positivity
  have ha1 : gainArgumentDeriv p ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hden)).2
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hdlo ha0
  have hnumlo : -1 ≤ logQuotientDeriv (gainArgument p) * gainArgumentDeriv p := by
    linarith only [hmul, ha1]
  have hnumhi := mul_nonpos_of_nonpos_of_nonneg hdhi ha0
  have hden1 : 1 ≤ 1 + p := by linarith
  have hden2 : 1 ≤ (1 + p) ^ 2 := by nlinarith [sq_nonneg p]
  have hfirst : -1 ≤ logQuotientDeriv (gainArgument p) * gainArgumentDeriv p / (1 + p) := by
    apply (le_div_iff₀ hden).2
    linarith only [hden1, hnumlo]
  have hsecond : logQuotient (gainArgument p) / (1 + p) ^ 2 ≤ 1 :=
    (div_le_self hq0 hden2).trans hq1
  refine ⟨normalizedSecondGainDeriv p, hnorm, ?_, ?_⟩
  · unfold normalizedSecondGainDeriv
    linarith only [hfirst, hsecond]
  · exact sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg hnumhi hden.le).trans
      (div_nonneg hq0 (sq_nonneg _)))

private theorem gain_two_exact (q : ℝ) :
    gain 2 q = log (1 + 1 / (q ^ 2 + q)) := by
  have h : powerSum 2 q = q ^ 2 + q := by
    calc
      powerSum 2 q = powerSum 1 q + q ^ (1 + 1) := powerSum_succ 1 q
      _ = (powerSum 0 q + q ^ (0 + 1)) + q ^ (1 + 1) := by rw [powerSum_succ 0 q]
      _ = q ^ 2 + q := by norm_num [powerSum] <;> ring
  rw [gain, h]

private theorem normalizedSecondGain_inv {p : ℝ} (hp : 0 < p) :
    gain 2 p⁻¹ * (p⁻¹) ^ 2 = normalizedSecondGain p := by
  have hden : 0 < (p⁻¹) ^ 2 + p⁻¹ := by positivity
  have hden' : 0 < 1 + p := by positivity
  have he : 1 / ((p⁻¹) ^ 2 + p⁻¹) = p ^ 2 / (1 + p) := by
    apply (div_eq_div_iff hden.ne' hden'.ne').2
    field_simp [hp.ne'] <;> ring
  rw [gain_two_exact, he, normalizedSecondGain_eq hp]
  simp only [inv_pow, div_eq_mul_inv]

private def correction (s : ℝ) : ℝ :=
  2 * normalizedSecondGain (exp (-s / 2))

private def residual (L a : ℝ) : ℝ :=
  exp a * (1 + a / L) - correction (L + a)

theorem secondOffset_tendsto : Tendsto secondOffset atTop (𝓝 (log (2 : ℝ))) := by
  have h : Tendsto (d 2) atTop (𝓝 (log (2 : ℝ))) :=
    fixed_layer_root_offset_tendsto (j := 2) (by norm_num)
  exact h.comp tendsto_exp_atTop

private theorem residual_at_secondOffset :
    ∀ᶠ L : ℝ in atTop, residual L (secondOffset L) = 0 := by
  have hroot := tendsto_exp_atTop.eventually (actual_root_equation (j := 2) (by norm_num))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hroot] with L hL h
  let q := cutoff 2 (referencePrice (exp L))
  have hq : 0 < q := by
    have hq2 : 2 < q := h.2.1
    linarith
  have hb : 0 < secondOffset L := h.1
  have harg : 0 < 1 + secondOffset L / L := by positivity
  have hgain : 0 < gain 2 q * q ^ 2 :=
    mul_pos (gain_pos hq (by norm_num)) (sq_pos_of_pos hq)
  have heq := h.2.2
  change secondOffset L + log (1 + secondOffset L / log (exp L)) =
    log ((2 : ℕ) : ℝ) + log (gain 2 q * q ^ 2) at heq
  simp only [log_exp, Nat.cast_ofNat] at heq
  have hexp := congrArg exp heq
  simp only [exp_add, exp_log harg, exp_log (by norm_num : (0 : ℝ) < 2),
    exp_log hgain] at hexp
  have hoffset : secondOffset L = 2 * log q - L := by
    simp only [secondOffset, d, q, Nat.cast_ofNat, log_exp]
  have hrecip : (exp (-(L + secondOffset L) / 2))⁻¹ = q := by
    rw [show -(L + secondOffset L) / 2 = -log q by linarith only [hoffset],
      exp_neg, inv_inv, exp_log hq]
  have hnormalized := normalizedSecondGain_inv (exp_pos (-(L + secondOffset L) / 2))
  rw [hrecip] at hnormalized
  unfold residual correction
  rw [hexp, hnormalized, sub_self]

private theorem correction_hasDerivAt {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    ∃ c : ℝ, HasDerivAt correction (-c) (L + a) ∧ -(16 / L ^ 2) ≤ c ∧ c ≤ 0 := by
  let p : ℝ := exp (-(L + a) / 2)
  have hp : 0 < p := exp_pos _
  obtain ⟨D, hD, hDlo, hDhi⟩ := normalizedSecondGain_hasDerivAt_bounded hp
  have hinner : HasDerivAt (fun s : ℝ => exp (-s / 2)) (-p / 2) (L + a) := by
    convert (((hasDerivAt_id (L + a)).neg.div_const 2).exp) using 1 <;>
      simp [p, id_eq] <;> ring
  have hc : HasDerivAt correction (-(p * D)) (L + a) := by
    have hh := (hD.comp (L + a) hinner).const_mul 2
    convert hh using 1 <;> first | rfl | simp [correction, Function.comp_def, p] <;> ring
  have hpbound : p ≤ 8 / L ^ 2 := by
    have hs : L ^ 2 / 8 ≤ exp ((L + a) / 2) := by
      have hquad := quadratic_le_exp_of_nonneg (show 0 ≤ (L + a) / 2 by linarith)
      nlinarith only [hquad, mul_nonneg hL.le ha, sq_nonneg a, hL, ha]
    calc
      p = 1 / exp ((L + a) / 2) := by
        dsimp only [p]
        rw [show -(L + a) / 2 = -((L + a) / 2) by ring, exp_neg, one_div]
      _ ≤ 1 / (L ^ 2 / 8) := one_div_le_one_div_of_le (by positivity) hs
      _ = 8 / L ^ 2 := by field_simp [hL.ne'] <;> ring
  refine ⟨p * D, hc, ?_, mul_nonpos_of_nonneg_of_nonpos hp.le hDhi⟩
  have hmul := mul_le_mul_of_nonneg_left hDlo hp.le
  rw [show (16 : ℝ) / L ^ 2 = 2 * (8 / L ^ 2) by ring]
  linarith only [hmul, hpbound]

private theorem residual_left_hasDerivAt {L a c : ℝ} (hL : 0 < L)
    (hc : HasDerivAt correction (-c) (L + a)) :
    HasDerivAt (fun t => residual t a) (-(exp a * a) / L ^ 2 + c) L := by
  have hg := (((hasDerivAt_const L a).fun_div (hasDerivAt_id L) hL.ne').const_add 1).const_mul
    (exp a)
  have hh := hc.comp L ((hasDerivAt_id L).add_const a)
  convert hg.sub hh using 1
  · funext t
    rfl
  · simp [Function.comp_def]
    ring

private theorem residual_right_hasDerivAt {L a c : ℝ}
    (hc : HasDerivAt correction (-c) (L + a)) :
    HasDerivAt (residual L) (exp a * (1 + (a + 1) / L) + c) a := by
  have hg := (hasDerivAt_exp a).mul (((hasDerivAt_id a).div_const L).const_add 1)
  have hh := hc.comp a ((hasDerivAt_id a).const_add L)
  convert hg.sub hh using 1
  · funext t
    rfl
  · simp [Function.comp_def, add_div]
    ring

private def offsetMin : ℝ := log 2 / 2

private def offsetMax : ℝ := 2 * log 2

private def derivativeBound : ℝ := exp offsetMax * offsetMax + 16

private theorem offsetMin_pos : 0 < offsetMin := div_pos log_two_pos (by norm_num)

private theorem offsetMax_pos : 0 < offsetMax := mul_pos (by norm_num) log_two_pos

private theorem derivativeBound_pos : 0 < derivativeBound :=
  add_pos (mul_pos (exp_pos _) offsetMax_pos) (by norm_num)

private theorem residual_left_deriv_bounds {L a : ℝ} (hL : 0 < L)
    (ha : a ∈ Set.Icc offsetMin offsetMax) :
    -(derivativeBound / L ^ 2) ≤ deriv (fun t => residual t a) L ∧
      deriv (fun t => residual t a) L < 0 := by
  have ha0 := offsetMin_pos.trans_le ha.1
  obtain ⟨c, hc, hclo, hchi⟩ := correction_hasDerivAt hL ha0.le
  rw [(residual_left_hasDerivAt hL hc).deriv]
  have hprod := mul_le_mul (exp_le_exp.mpr ha.2) ha.2 ha0.le (exp_pos _).le
  have hratio := div_le_div_of_nonneg_right hprod (sq_nonneg L)
  have hpos := div_pos (mul_pos (exp_pos a) ha0) (sq_pos_of_pos hL)
  simp only [neg_div]
  constructor
  · simp only [derivativeBound, add_div]
    linarith only [hratio, hclo]
  · linarith only [hpos, hchi]

private theorem residual_right_deriv_lower {L a : ℝ} (hL : 0 < L)
    (ha : offsetMin ≤ a) (hsmall : 16 / L ^ 2 ≤ offsetMin) :
    1 ≤ deriv (residual L) a := by
  have ha0 := offsetMin_pos.trans_le ha
  obtain ⟨c, hc, hclo, _⟩ := correction_hasDerivAt hL ha0.le
  rw [(residual_right_hasDerivAt hc).deriv]
  have hfac : 1 ≤ 1 + (a + 1) / L := by
    have hh : 0 ≤ (a + 1) / L := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left hfac (exp_pos a).le
  have he := add_one_le_exp a
  linarith only [hmul, he, ha, hclo, hsmall]

private theorem mvt_difference {f : ℝ → ℝ} {r s a b : ℝ}
    (ha : a ∈ Set.Icc r s) (hb : b ∈ Set.Icc r s)
    (hd : ∀ x ∈ Set.Icc r s, DifferentiableAt ℝ f x) :
    ∃ z ∈ Set.Icc r s, f b - f a = (b - a) * deriv f z := by
  have ordered (x y : ℝ) (hx : x ∈ Set.Icc r s) (hy : y ∈ Set.Icc r s) (hxy : x < y) :
      ∃ z ∈ Set.Icc r s, f y - f x = (y - x) * deriv f z := by
    have hsub : Set.Icc x y ⊆ Set.Icc r s := fun t ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    have hcont : ContinuousOn f (Set.Icc x y) := fun t ht =>
      (hd t (hsub ht)).continuousAt.continuousWithinAt
    obtain ⟨z, hz, hzeq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy hcont
      (fun t ht => (hd t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt)
    refine ⟨z, hsub ⟨hz.1.le, hz.2.le⟩, ?_⟩
    have he := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).1 hzeq
    simpa only [mul_comm] using he.symm
  rcases lt_trichotomy a b with hab | hab | hab
  · exact ordered a b ha hb hab
  · subst b
    exact ⟨a, ha, by simp⟩
  · obtain ⟨z, hz, he⟩ := ordered b a hb ha hab
    refine ⟨z, hz, ?_⟩
    calc
      f b - f a = -(f a - f b) := by ring
      _ = -((a - b) * deriv f z) := by rw [he]
      _ = (b - a) * deriv f z := by ring

private theorem eventually_offset_bounds :
    ∀ᶠ L : ℝ in atTop, secondOffset L ∈ Set.Icc offsetMin offsetMax := by
  have hlo : offsetMin < log 2 := by unfold offsetMin; linarith [log_two_pos]
  have hhi : log 2 < offsetMax := by unfold offsetMax; linarith [log_two_pos]
  filter_upwards [secondOffset_tendsto.eventually (eventually_ge_nhds hlo),
    secondOffset_tendsto.eventually (eventually_le_nhds hhi)] with L hL hU
  exact ⟨hL, hU⟩

private theorem eventually_offset_difference :
    ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, u < v →
      0 < secondOffset v - secondOffset u ∧
      secondOffset v - secondOffset u ≤ (v - u) * (derivativeBound / u ^ 2) := by
  have hsmall : Tendsto (fun L : ℝ => 16 / L ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have htail : ∀ᶠ L : ℝ in atTop, 0 < L ∧
      secondOffset L ∈ Set.Icc offsetMin offsetMax ∧
      residual L (secondOffset L) = 0 ∧ 16 / L ^ 2 ≤ offsetMin := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_offset_bounds,
      residual_at_secondOffset, hsmall.eventually (eventually_le_nhds offsetMin_pos)]
      with L hL hb hr hs
    exact ⟨hL, hb, hr, hs⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 htail
  filter_upwards [eventually_ge_atTop T] with u hu
  intro v huv
  obtain ⟨hu0, hbu, hru, _⟩ := hT u hu
  obtain ⟨hv0, hbv, hrv, hsv⟩ := hT v (hu.trans huv.le)
  obtain ⟨x, hx, hxeq⟩ := mvt_difference (f := fun t => residual t (secondOffset u))
    (r := u) (s := v) (a := u) (b := v) ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ (by
      intro t ht
      have ht0 := hu0.trans_le ht.1
      obtain ⟨c, hc, _, _⟩ := correction_hasDerivAt ht0 (offsetMin_pos.le.trans hbu.1)
      exact (residual_left_hasDerivAt ht0 hc).differentiableAt)
  obtain ⟨y, hy, hyeq⟩ := mvt_difference (f := residual v) hbu hbv (by
    intro t ht
    obtain ⟨c, hc, _, _⟩ := correction_hasDerivAt hv0 (offsetMin_pos.le.trans ht.1)
    exact (residual_right_hasDerivAt hc).differentiableAt)
  have hx0 := hu0.trans_le hx.1
  obtain ⟨hleftlo, hlefthi⟩ := residual_left_deriv_bounds hx0 hbu
  have hright := residual_right_deriv_lower hv0 hy.1 hsv
  have hsum :
      (secondOffset v - secondOffset u) * deriv (residual v) y =
        (v - u) * (-deriv (fun t => residual t (secondOffset u)) x) := by
    rw [hru, sub_zero] at hxeq
    rw [hrv, zero_sub] at hyeq
    calc
      _ = -residual v (secondOffset u) := hyeq.symm
      _ = (v - u) * (-deriv (fun t => residual t (secondOffset u)) x) := by
        rw [hxeq] <;> ring
  have hdiff : 0 < secondOffset v - secondOffset u := by
    by_contra! hnonpos
    have hlo := mul_pos (sub_pos.mpr huv) (neg_pos.mpr hlefthi)
    have hhi := mul_nonpos_of_nonpos_of_nonneg hnonpos (by linarith only [hright])
    rw [← hsum] at hlo
    exact (not_lt_of_ge hhi) hlo
  have hsq : u ^ 2 ≤ x ^ 2 := by
    nlinarith only [sq_nonneg (x - u), mul_nonneg hu0.le (sub_nonneg.mpr hx.1)]
  have hratio : derivativeBound / x ^ 2 ≤ derivativeBound / u ^ 2 :=
    div_le_div_of_nonneg_left derivativeBound_pos.le (sq_pos_of_pos hu0) hsq
  refine ⟨hdiff, ?_⟩
  calc
    secondOffset v - secondOffset u ≤
        (secondOffset v - secondOffset u) * deriv (residual v) y := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hright hdiff.le
    _ = (v - u) * (-deriv (fun t => residual t (secondOffset u)) x) := hsum
    _ ≤ (v - u) * (derivativeBound / u ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hleftlo, hratio]) (sub_nonneg.mpr huv.le)

theorem literal_second_cutoff_offset_window :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ u v : ℝ,
      R - 1 ≤ u → u < v → v ≤ R + 1 →
        |secondOffset v - secondOffset u| ≤ C * (v - u) / R ^ 2 := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 eventually_offset_difference
  refine ⟨4 * derivativeBound, mul_pos (by norm_num) derivativeBound_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (T + 1), eventually_ge_atTop (2 : ℝ)] with R hR hR2
  intro u v hu huv _
  obtain ⟨hdpos, hd⟩ := hT u (by linarith) v huv
  have hR0 : 0 < R := by linarith
  have hu0 : 0 < u := by linarith
  have hle : R / 2 ≤ u := by linarith
  have hs : (R / 2) ^ 2 ≤ u ^ 2 := by
    nlinarith only [sq_nonneg (u - R / 2), mul_nonneg (show 0 ≤ R / 2 by positivity)
      (sub_nonneg.mpr hle)]
  have hratio := div_le_div_of_nonneg_left derivativeBound_pos.le
    (sq_pos_of_pos (show 0 < R / 2 by positivity)) hs
  rw [abs_of_pos hdpos]
  calc
    secondOffset v - secondOffset u ≤ (v - u) * (derivativeBound / u ^ 2) := hd
    _ ≤ (v - u) * (derivativeBound / (R / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr huv.le)
    _ = (4 * derivativeBound) * (v - u) / R ^ 2 := by field_simp [hR0.ne'] <;> ring

private theorem phase_secant_identity {u v : ℝ}
    (hu : secondOffset u ≠ 0) (hv : secondOffset v ≠ 0) (huv : u < v) :
    (secondPhase v - secondPhase u) / (v - u) =
      1 / secondOffset v -
        (u / (secondOffset u * secondOffset v)) *
          ((secondOffset v - secondOffset u) / (v - u)) := by
  unfold secondPhase
  field_simp [hu, hv, sub_ne_zero.mpr huv.ne'] <;> ring

private theorem eventually_phase_secant_error :
    ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, u < v →
      |(secondPhase v - secondPhase u) / (v - u) - 1 / secondOffset v| ≤
        (derivativeBound / offsetMin ^ 2) / u := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 eventually_offset_bounds
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ),
    eventually_offset_difference] with u hu hu0 hdiff
  intro v huv
  obtain ⟨hdpos, hd⟩ := hdiff v huv
  have hbu := (hT u hu).1
  have hbv := (hT v (hu.trans huv.le)).1
  have hbu0 := offsetMin_pos.trans_le hbu
  have hbv0 := offsetMin_pos.trans_le hbv
  have hΔ := sub_pos.mpr huv
  have hslope : (secondOffset v - secondOffset u) / (v - u) ≤
      derivativeBound / u ^ 2 := (div_le_iff₀ hΔ).2 (by simpa only [mul_comm] using hd)
  have hproduct : offsetMin ^ 2 ≤ secondOffset u * secondOffset v := by
    simpa only [pow_two] using mul_le_mul hbu hbv offsetMin_pos.le hbu0.le
  have hfac : u / (secondOffset u * secondOffset v) ≤ u / offsetMin ^ 2 :=
    div_le_div_of_nonneg_left hu0.le (sq_pos_of_pos offsetMin_pos) hproduct
  have hfac0 : 0 ≤ u / (secondOffset u * secondOffset v) := by positivity
  have hslope0 : 0 ≤ (secondOffset v - secondOffset u) / (v - u) :=
    div_nonneg hdpos.le hΔ.le
  rw [phase_secant_identity hbu0.ne' hbv0.ne' huv, sub_right_comm, sub_self, zero_sub,
    abs_neg, abs_of_nonneg (mul_nonneg hfac0 hslope0)]
  calc
    _ ≤ (u / offsetMin ^ 2) * (derivativeBound / u ^ 2) :=
      mul_le_mul hfac hslope hslope0 (by positivity)
    _ = (derivativeBound / offsetMin ^ 2) / u := by
      field_simp [hu0.ne', offsetMin_pos.ne'] <;> ring

/-- The secant approaches `1 / log 2` uniformly over every right endpoint
above the left endpoint. In particular this applies on windows of fixed width. -/
theorem literal_second_cutoff_phase_secant_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, u < v →
      |(secondPhase v - secondPhase u) / (v - u) - 1 / log 2| < ε := by
  have hinv : Tendsto (fun v : ℝ => 1 / secondOffset v) atTop (𝓝 (1 / log 2)) :=
    tendsto_const_nhds.div secondOffset_tendsto log_two_pos.ne'
  have hinvclose : ∀ᶠ v : ℝ in atTop, |1 / secondOffset v - 1 / log 2| < ε / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 hinv) (ε / 2) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hinvclose
  have herrlim : Tendsto (fun u : ℝ => (derivativeBound / offsetMin ^ 2) / u)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have herrsmall := herrlim.eventually (eventually_lt_nhds (show 0 < ε / 2 by positivity))
  filter_upwards [eventually_ge_atTop T, eventually_phase_secant_error, herrsmall]
    with u hu herr hsmall
  intro v huv
  have hr := hT v (hu.trans huv.le)
  have hl := (herr v huv).trans_lt hsmall
  let s := (secondPhase v - secondPhase u) / (v - u)
  change |s - 1 / log 2| < ε
  calc
    |s - 1 / log 2| =
        |(s - 1 / secondOffset v) + (1 / secondOffset v - 1 / log 2)| := by
          rw [sub_add_sub_cancel]
    _ ≤ |s - 1 / secondOffset v| + |1 / secondOffset v - 1 / log 2| := abs_add_le _ _
    _ < ε := by
      change |s - 1 / secondOffset v| < ε / 2 at hl
      linarith only [hl, hr]

/-- Positive bounds for composing the actual cutoff phase with the clock
secant on `[R - 1, R + 1]`. -/
theorem literal_second_cutoff_phase_secant :
    ∀ᶠ R : ℝ in atTop, ∀ u v : ℝ, R - 1 ≤ u → u < v → v ≤ R + 1 →
      1 / (2 * log 2) ≤ (secondPhase v - secondPhase u) / (v - u) ∧
        (secondPhase v - secondPhase u) / (v - u) ≤ 2 / log 2 := by
  have hc : 0 < 1 / log (2 : ℝ) := one_div_pos.mpr log_two_pos
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (literal_second_cutoff_phase_secant_uniform (show 0 < (1 / log 2) / 2 by positivity))
  filter_upwards [eventually_ge_atTop (T + 1)] with R hR
  intro u v hu huv _
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (hT u (by linarith) v huv)
  have hl : (1 / log (2 : ℝ)) / 2 = 1 / (2 * log 2) := by
    field_simp [log_two_pos.ne'] <;> ring
  have hh : 2 * (1 / log (2 : ℝ)) = 2 / log 2 := by ring
  constructor <;> linarith only [hlo, hhi, hc, hl, hh]

#print axioms normalizedSecondGain_hasDerivAt_bounded
#print axioms literal_second_cutoff_offset_window
#print axioms literal_second_cutoff_phase_secant_uniform
#print axioms literal_second_cutoff_phase_secant

end D5.S3.Arith.Robin.PriceRecord.LiteralSecondCutoffPhaseSecant
