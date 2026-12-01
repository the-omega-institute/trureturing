/- GID: D5/S3/Arith/Robin/PriceRecord/FixedBIntegerClock
   generality: I
   mirror-B: D5/B/S3/Arith/Robin/PriceRecord/FixedBIntegerClock
   mirror-E: none(waiver:elementary-asymptotic-analysis)
   anchors: []
   utility: none
   digest: The perturbed exact integer clock has a unique large root near the unperturbed root. -/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The late roots of the original inverse clock with a fixed real perturbation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.FixedBIntegerClock

open Real Filter Set
open scoped Topology

/-- The unperturbed clock price at log scale `L`. -/
def basePrice (L : ℝ) : ℝ := log 2 * exp (-L) / L

/-- The full price after equation (19) of the fixed-clock construction. -/
def price (ε B L : ℝ) : ℝ :=
  log 2 * exp (-L) / L - B * exp (-(1 + ε) * L) * L ^ 4

private def clockPower (e : ℤ) : ℝ := (2 : ℝ) ^ (e + 2 : ℤ)

/-- The exact price for integer height `e`. -/
def targetPrice (e : ℤ) : ℝ := log (1 + 1 / ((2 : ℝ) ^ (e + 2 : ℤ) - 2))

/-- The original logarithmic inverse clock on the positive-price branch. -/
def inverseClock (ε B L : ℝ) : ℝ :=
  log (2 + 1 / (exp (price ε B L) - 1)) / log 2 - 2

private theorem logTwo_pos : 0 < log 2 := log_pos (by norm_num)

private theorem clockPower_eq_exp (e : ℤ) :
    clockPower e = exp (log 2 * ((e : ℝ) + 2)) := by
  unfold clockPower
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
  push_cast
  rfl

private theorem clockDen_pos {e : ℤ} (he : 0 ≤ e) : 0 < clockPower e - 2 := by
  have hcast : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have harg : log 2 < log 2 * ((e : ℝ) + 2) := by
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (show (1 : ℝ) < (e : ℝ) + 2 by linarith only [hcast]) logTwo_pos
  rw [clockPower_eq_exp]
  apply sub_pos.mpr
  calc
    (2 : ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
    _ < _ := exp_lt_exp.mpr harg

theorem targetPrice_pos {e : ℤ} (he : 0 ≤ e) : 0 < targetPrice e := by
  change 0 < log (1 + 1 / (clockPower e - 2))
  exact log_pos (lt_add_of_pos_right _ (one_div_pos.mpr (clockDen_pos he)))

theorem targetPrice_tendsto_zero : Tendsto targetPrice atTop (𝓝 0) := by
  have hshift : Tendsto (fun e : ℤ => (e : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_intCast_atTop_atTop
  have hpow : Tendsto clockPower atTop atTop :=
    (tendsto_exp_atTop.comp (Tendsto.const_mul_atTop logTwo_pos hshift)).congr
      (fun e => (clockPower_eq_exp e).symm)
  have hden : Tendsto (fun e => clockPower e - 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(2 : ℝ)) hpow
  have harg : Tendsto (fun e => 1 + 1 / (clockPower e - 2)) atTop (𝓝 1) := by
    simpa only [one_div, Pi.inv_apply, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add hden.inv_tendsto_atTop
  change Tendsto (fun e => log (1 + 1 / (clockPower e - 2))) atTop (𝓝 0)
  simpa only [log_one] using harg.log one_ne_zero

/-- At a nonnegative integer height and positive price, the two exact clock equations agree. -/
theorem inverseClock_eq_iff {ε B L : ℝ} {e : ℤ} (he : 0 ≤ e)
    (ha : 0 < price ε B L) :
    inverseClock ε B L = (e : ℝ) ↔ price ε B L = targetPrice e := by
  let a := price ε B L
  let d := clockPower e - 2
  have hd : 0 < d := clockDen_pos he
  have hExp : 0 < exp a - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ha)
  have harg : 0 < 2 + 1 / (exp a - 1) :=
    add_pos (by norm_num) (one_div_pos.mpr hExp)
  have htargetArg : 0 < 1 + 1 / d := add_pos zero_lt_one (one_div_pos.mpr hd)
  have hLog : log (clockPower e) = log 2 * ((e : ℝ) + 2) := by
    rw [clockPower_eq_exp, log_exp]
  constructor
  · intro h
    change log (2 + 1 / (exp a - 1)) / log 2 - 2 = (e : ℝ) at h
    have hdiv : log (2 + 1 / (exp a - 1)) / log 2 = (e : ℝ) + 2 := by
      linarith only [h]
    have hlogs : log (2 + 1 / (exp a - 1)) = log (clockPower e) := by
      rw [hLog, mul_comm (log 2)]
      exact (div_eq_iff logTwo_pos.ne').mp hdiv
    have heq : 2 + 1 / (exp a - 1) = clockPower e :=
      log_injOn_pos harg
        (show 0 < clockPower e from (by norm_num : (0 : ℝ) < 2).trans (sub_pos.mp hd)) hlogs
    have hinv : 1 / (exp a - 1) = d := by
      dsimp only [d]
      linarith only [heq]
    have hsub : exp a - 1 = 1 / d := by
      simpa only [one_div, inv_inv] using congrArg (fun x : ℝ => x⁻¹) hinv
    change a = log (1 + 1 / d)
    rw [show 1 + 1 / d = exp a by linarith only [hsub], log_exp]
  · intro h
    change a = log (1 + 1 / d) at h
    have hexp : exp a = 1 + 1 / d := by rw [h, exp_log htargetArg]
    have hsub : exp a - 1 = 1 / d := by linarith only [hexp]
    have hinv : 1 / (exp a - 1) = d := by simp only [hsub, one_div, inv_inv]
    change log (2 + 1 / (exp a - 1)) / log 2 - 2 = (e : ℝ)
    rw [hinv, show 2 + d = clockPower e by dsimp only [d]; ring,
      hLog, mul_comm (log 2), mul_div_cancel_right₀ _ logTwo_pos.ne', add_sub_cancel_right]

private theorem basePrice_pos {L : ℝ} (hL : 0 < L) : 0 < basePrice L :=
  div_pos (mul_pos logTwo_pos (exp_pos _)) hL

private theorem basePrice_eq_iff {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    basePrice L = t ↔ L * exp L = log 2 / t := by
  have hprod : L * exp L ≠ 0 := (mul_pos hL (exp_pos _)).ne'
  have hbase : basePrice L = log 2 / (L * exp L) := by
    unfold basePrice
    rw [exp_neg]
    field_simp [hL.ne', (exp_pos L).ne'] <;> ring
  rw [hbase, div_eq_iff hprod, eq_div_iff ht.ne', mul_comm t (L * exp L)]
  exact eq_comm

private theorem mul_exp_strictMonoOn :
    StrictMonoOn (fun L : ℝ => L * exp L) (Ici 0) := by
  intro x _ y hy hxy
  exact (mul_lt_mul_of_pos_right hxy (exp_pos x)).trans_le
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hxy.le) hy)

private theorem exists_reference (e : ℤ) :
    ∃ L : ℝ, 0 < L ∧ (0 ≤ e → basePrice L = targetPrice e) := by
  by_cases he : 0 ≤ e
  · let m := log 2 / targetPrice e
    have hm : 0 < m := div_pos logTwo_pos (targetPrice_pos he)
    have hmem : m ∈ Icc ((0 : ℝ) * exp 0) (m * exp m) :=
      ⟨by simpa only [zero_mul] using hm.le,
        le_mul_of_one_le_right hm.le (one_le_exp_iff.mpr hm.le)⟩
    have hcont : Continuous (fun L : ℝ => L * exp L) := continuous_id.mul continuous_exp
    obtain ⟨L, hL, hEq⟩ := intermediate_value_Icc hm.le hcont.continuousOn hmem
    have hLne : L ≠ 0 := by
      intro hz
      have hmz : m = 0 := by simpa only [hz, zero_mul] using hEq.symm
      exact hm.ne' hmz
    have hLpos : 0 < L := lt_of_le_of_ne hL.1 (Ne.symm hLne)
    exact ⟨L, hLpos, fun _ => (basePrice_eq_iff hLpos (targetPrice_pos he)).2 hEq⟩
  · exact ⟨1, zero_lt_one, fun h => (he h).elim⟩

/-- The positive unperturbed root for each nonnegative height. -/
def reference (e : ℤ) : ℝ := Classical.choose (exists_reference e)

theorem reference_pos (e : ℤ) : 0 < reference e := (Classical.choose_spec (exists_reference e)).1

theorem reference_price (ε : ℝ) {e : ℤ} (he : 0 ≤ e) :
    price ε 0 (reference e) = targetPrice e := by
  unfold price
  simp only [zero_mul, sub_zero]
  exact (Classical.choose_spec (exists_reference e)).2 he

theorem reference_tendsto : Tendsto reference atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  let r := max c 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right c 1)
  have hm : 0 < r * exp r := mul_pos hr (exp_pos _)
  have hsmall : 0 < log 2 / (r * exp r) := div_pos logTwo_pos hm
  filter_upwards [targetPrice_tendsto_zero.eventually (eventually_lt_nhds hsmall),
    eventually_ge_atTop (0 : ℤ)] with e heSmall he
  have ht := targetPrice_pos he
  have hbase : basePrice (reference e) = targetPrice e :=
    (Classical.choose_spec (exists_reference e)).2 he
  have hEq := (basePrice_eq_iff (reference_pos e) ht).mp hbase
  have hprod : r * exp r < reference e * exp (reference e) := by
    rw [hEq]
    exact (lt_div_iff₀ ht).mpr
      (by simpa only [mul_comm] using (lt_div_iff₀ hm).mp heSmall)
  have hlt : r < reference e :=
    (mul_exp_strictMonoOn.lt_iff_lt hr.le (reference_pos e).le).mp hprod
  exact (le_max_left c 1).trans hlt.le

private def decay (ε : ℝ) (n : ℕ) (L : ℝ) : ℝ := exp (-ε * L) * L ^ n

private theorem decay_tendsto_zero {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Tendsto (decay ε n) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) ε hε).congr fun x => ?_
  simp only [decay, Real.rpow_natCast, mul_comm]

private def relativeFactor (ε B L : ℝ) : ℝ := 1 - (B / log 2) * decay ε 5 L

private theorem exp_split (ε L : ℝ) : exp (-(1 + ε) * L) = exp (-L) * exp (-ε * L) := by
  rw [show -(1 + ε) * L = -L + -ε * L by ring, exp_add]

private theorem price_eq_mul_factor {ε B L : ℝ} (hL : 0 < L) :
    price ε B L = basePrice L * relativeFactor ε B L := by
  unfold price basePrice relativeFactor decay
  rw [exp_split]
  field_simp [hL.ne', logTwo_pos.ne'] <;> ring

private theorem factor_tendsto_one {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    Tendsto (relativeFactor ε B) atTop (𝓝 1) := by
  change Tendsto (fun L : ℝ => 1 - (B / log 2) * decay ε 5 L) atTop (𝓝 1)
  simpa only [mul_zero, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((decay_tendsto_zero hε 5).const_mul (B / log 2))

private def derivativeFactor (ε B L : ℝ) : ℝ :=
  -(1 + 1 / L) + (B / log 2) * ((1 + ε) * decay ε 5 L - 4 * decay ε 4 L)

private theorem hasDerivAt_price {ε B L : ℝ} (hL : 0 < L) :
    HasDerivAt (price ε B) (basePrice L * derivativeFactor ε B L) L := by
  have hb := ((hasDerivAt_neg' L).exp.const_mul (log 2)).fun_div (hasDerivAt_id' L) hL.ne'
  have hp := (((hasDerivAt_const_mul (x := L) (-(1 + ε))).exp.const_mul B).mul
    (hasDerivAt_pow 4 L))
  apply (hb.sub hp).congr_deriv
  dsimp only [basePrice, derivativeFactor, decay]
  rw [exp_split]
  field_simp [hL.ne', logTwo_pos.ne'] <;> ring

private theorem derivativeFactor_tendsto {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    Tendsto (derivativeFactor ε B) atTop (𝓝 (-1)) := by
  have hi : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hc := (((decay_tendsto_zero hε 5).const_mul (1 + ε)).sub
    ((decay_tendsto_zero hε 4).const_mul (4 : ℝ))).const_mul (B / log 2)
  change Tendsto (fun L : ℝ =>
    -(1 + 1 / L) + (B / log 2) * ((1 + ε) * decay ε 5 L - 4 * decay ε 4 L)) atTop (𝓝 (-1))
  simpa only [one_div, add_zero, mul_zero, sub_zero] using
    ((tendsto_const_nhds (x := (1 : ℝ))).add hi).neg.add hc

private theorem exists_price_strictAntiOn {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ StrictAntiOn (price ε B) (Ici R) := by
  have hneg : ∀ᶠ L : ℝ in atTop, derivativeFactor ε B L < 0 :=
    (derivativeFactor_tendsto hε B).eventually (eventually_lt_nhds (by norm_num))
  obtain ⟨r, hr⟩ := eventually_atTop.mp hneg
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right r 1)
  have hcont : ContinuousOn (price ε B) (Ici R) := by
    intro x hx
    exact (hasDerivAt_price (hR.trans_le hx)).continuousAt.continuousWithinAt
  refine ⟨R, hR, strictAntiOn_of_deriv_neg (convex_Ici R) hcont ?_⟩
  intro x hx
  have hxR : R ≤ x := interior_subset hx
  rw [(hasDerivAt_price (hR.trans_le hxR)).deriv]
  exact mul_neg_of_pos_of_neg (basePrice_pos (hR.trans_le hxR))
    (hr x ((le_max_left r 1).trans hxR))

private theorem basePrice_add (r t : ℝ) :
    basePrice (r + t) = exp (-t) * (log 2 * exp (-r) / (r + t)) := by
  unfold basePrice
  rw [show -(r + t) = -t + -r by ring, exp_add]
  ring

private theorem price_bracket {ε B r : ℝ} (hr : 0 < r - 1)
    (hlo : exp (-1) < relativeFactor ε B (r - 1))
    (hhi : relativeFactor ε B (r + 1) < exp 1) :
    price ε B (r + 1) < basePrice r ∧ basePrice r < price ε B (r - 1) := by
  have hr0 : 0 < r := by linarith only [hr]
  have hr1 : 0 < r + 1 := by linarith only [hr]
  have hnum : 0 ≤ log 2 * exp (-r) := (mul_pos logTwo_pos (exp_pos _)).le
  have hleft : exp 1 * basePrice r ≤ basePrice (r - 1) := by
    rw [sub_eq_add_neg, basePrice_add, neg_neg]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnum hr (by linarith))
      (exp_pos _).le
  have hright : basePrice (r + 1) ≤ exp (-1) * basePrice r := by
    rw [basePrice_add]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnum hr0 (by linarith))
      (exp_pos _).le
  have hexp : exp 1 * exp (-1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  constructor
  · rw [price_eq_mul_factor hr1, mul_comm (basePrice (r + 1))]
    calc
      _ < exp 1 * basePrice (r + 1) := mul_lt_mul_of_pos_right hhi (basePrice_pos hr1)
      _ ≤ exp 1 * (exp (-1) * basePrice r) := mul_le_mul_of_nonneg_left hright (exp_pos _).le
      _ = basePrice r := by rw [← mul_assoc, hexp, one_mul]
  · rw [price_eq_mul_factor hr, mul_comm (basePrice (r - 1))]
    calc
      basePrice r = exp (-1) * (exp 1 * basePrice r) := by
        rw [← mul_assoc, mul_comm (exp (-1)) (exp 1), hexp, one_mul]
      _ ≤ exp (-1) * basePrice (r - 1) := mul_le_mul_of_nonneg_left hleft (exp_pos _).le
      _ < _ := mul_lt_mul_of_pos_right hlo (basePrice_pos hr)

private theorem eventually_bracketed_root {ε : ℝ} (hε : 0 < ε) (B R : ℝ) (hR : 0 < R) :
    ∀ᶠ e : ℤ in atTop, ∃ L : ℝ,
      R ≤ L ∧ price ε B L = targetPrice e ∧ |L - reference e| ≤ 1 := by
  have hminus : Tendsto (fun e => reference e - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) reference_tendsto
  have hplus : Tendsto (fun e => reference e + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 reference_tendsto
  have hexpLow : exp (-1) < 1 := calc
    exp (-1) < exp 0 := exp_lt_exp.mpr (by norm_num)
    _ = 1 := exp_zero
  have hexpHigh : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  filter_upwards [eventually_ge_atTop (0 : ℤ), hminus.eventually_ge_atTop R,
    ((factor_tendsto_one hε B).comp hminus).eventually (eventually_gt_nhds hexpLow),
    ((factor_tendsto_one hε B).comp hplus).eventually (eventually_lt_nhds hexpHigh)]
    with e he hle hlo hhi
  let r := reference e
  have hr : 0 < r - 1 := hR.trans_le hle
  obtain ⟨hleft, hright⟩ := price_bracket hr hlo hhi
  have hbase : basePrice r = targetPrice e :=
    (Classical.choose_spec (exists_reference e)).2 he
  rw [hbase] at hleft hright
  have hcont : ContinuousOn (price ε B) (Icc (r - 1) (r + 1)) := by
    intro x hx
    exact (hasDerivAt_price (hr.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨L, hL, hEq⟩ := intermediate_value_Icc' (by linarith : r - 1 ≤ r + 1) hcont
    (show targetPrice e ∈ Icc (price ε B (r + 1)) (price ε B (r - 1)) from ⟨hleft.le, hright.le⟩)
  have hLlo : r - 1 ≤ L := hL.1
  have hLhi : L ≤ r + 1 := hL.2
  refine ⟨L, hle.trans hLlo, hEq, abs_le.mpr ⟨?_, ?_⟩⟩
  · change -1 ≤ L - r
    linarith only [hLlo]
  · change L - r ≤ 1
    linarith only [hLhi]

private theorem exists_large_roots {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ L : ℤ → ℝ, Tendsto L atTop atTop ∧ ∃ R : ℝ, 0 < R ∧
      ∀ᶠ e : ℤ in atTop,
        R ≤ L e ∧ price ε B (L e) = targetPrice e ∧ |L e - reference e| ≤ 1 ∧
          ∀ x : ℝ, R ≤ x → price ε B x = targetPrice e → x = L e := by
  classical
  obtain ⟨R, hR, hanti⟩ := exists_price_strictAntiOn hε B
  let Good (e : ℤ) (x : ℝ) := R ≤ x ∧ price ε B x = targetPrice e ∧ |x - reference e| ≤ 1
  let L (e : ℤ) : ℝ := if h : ∃ x, Good e x then Classical.choose h else 1
  have hgood : ∀ᶠ e in atTop, Good e (L e) :=
    (eventually_bracketed_root hε B R hR).mono fun e he => by
      change ∃ x, Good e x at he
      simpa only [L, dif_pos he] using (Classical.choose_spec he)
  have hT : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro c
    filter_upwards [hgood, reference_tendsto.eventually_ge_atTop (c + 1)] with e he hc
    have hlower := (abs_le.mp he.2.2).1
    linarith only [hc, hlower]
  refine ⟨L, hT, R, hR, ?_⟩
  filter_upwards [hgood] with e he
  exact ⟨he.1, he.2.1, he.2.2, fun x hx hEq => hanti.injOn hx he.1 (hEq.trans he.2.1.symm)⟩

/-- For fixed `B` the clock eventually follows the unique root above a fixed positive
threshold. Its reference is the actual `B = 0` clock. -/
theorem exists_fixedB_integerClock {ε : ℝ} (hε : 0 < ε) :
    ∃ clock : ℝ → ℤ → ℝ, clock 0 = reference ∧
      ∀ B : ℝ, Tendsto (clock B) atTop atTop ∧ ∃ R : ℝ, 0 < R ∧
        ∀ᶠ e : ℤ in atTop,
          R ≤ clock B e ∧ price ε B (clock B e) = targetPrice e ∧
          inverseClock ε B (clock B e) = (e : ℝ) ∧ |clock B e - clock 0 e| ≤ 1 ∧
            ∀ x : ℝ, R ≤ x → price ε B x = targetPrice e → x = clock B e := by
  classical
  let clock (B : ℝ) : ℤ → ℝ :=
    if B = 0 then reference else Classical.choose (exists_large_roots hε B)
  have hzero : clock 0 = reference := by simp [clock]
  refine ⟨clock, hzero, ?_⟩
  intro B
  have hlarge : Tendsto (clock B) atTop atTop ∧ ∃ R : ℝ, 0 < R ∧
      ∀ᶠ e : ℤ in atTop,
        R ≤ clock B e ∧ price ε B (clock B e) = targetPrice e ∧
        |clock B e - reference e| ≤ 1 ∧
          ∀ x : ℝ, R ≤ x → price ε B x = targetPrice e → x = clock B e := by
    by_cases hB : B = 0
    · subst B
      rw [hzero]
      obtain ⟨R, hR, hanti⟩ := exists_price_strictAntiOn hε 0
      refine ⟨reference_tendsto, R, hR, ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℤ), reference_tendsto.eventually_ge_atTop R]
        with e he hRe
      have hprice := reference_price ε he
      exact ⟨hRe, hprice, by simp, fun x hx hEq => hanti.injOn hx hRe (hEq.trans hprice.symm)⟩
    · simpa only [clock, if_neg hB] using (Classical.choose_spec (exists_large_roots hε B))
  obtain ⟨hT, R, hR, hsol⟩ := hlarge
  refine ⟨hT, R, hR, ?_⟩
  filter_upwards [hsol, eventually_ge_atTop (0 : ℤ)] with e he he0
  have hpos : 0 < price ε B (clock B e) := by rw [he.2.1]; exact targetPrice_pos he0
  refine ⟨he.1, he.2.1, (inverseClock_eq_iff he0 hpos).2 he.2.1, ?_, he.2.2.2⟩
  rw [hzero]
  exact he.2.2.1

/- Insert this block immediately before
   `end D5.S3.Arith.Robin.PriceRecord.FixedBIntegerClock`. -/

private theorem eventually_small_clock_coefficient {f : ℝ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℝ, |B| ≤ M → |(B / log 2) * f L| < δ := by
  have habs : Tendsto (fun L => |f L|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp hf
  have hscaled : Tendsto (fun L => (M / log 2) * |f L|) atTop (𝓝 0) := by
    simpa only [mul_zero] using habs.const_mul (M / log 2)
  filter_upwards [hscaled.eventually (eventually_lt_nhds hδ)] with L hL
  intro B hB
  calc
    |(B / log 2) * f L| = (|B| / log 2) * |f L| := by
      rw [abs_mul, abs_div, abs_of_pos logTwo_pos]
    _ ≤ (M / log 2) * |f L| := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hB logTwo_pos.le) (abs_nonneg _)
    _ < δ := hL

private theorem eventually_uniform_clock_factors {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℝ, |B| ≤ M →
      (exp (-1) < relativeFactor ε B L ∧ relativeFactor ε B L < exp 1) ∧
      (-2 ≤ derivativeFactor ε B L ∧ derivativeFactor ε B L ≤ -1 / 2) := by
  have hlo : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hhi : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have hδ : 0 < min (1 - exp (-1)) (exp 1 - 1) :=
    lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  have hdiff : Tendsto (fun L => (1 + ε) * decay ε 5 L - 4 * decay ε 4 L) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      ((decay_tendsto_zero hε 5).const_mul (1 + ε)).sub
        ((decay_tendsto_zero hε 4).const_mul (4 : ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_small_clock_coefficient (decay_tendsto_zero hε 5) M hδ,
    eventually_small_clock_coefficient hdiff M (show 0 < (1 / 4 : ℝ) by norm_num)]
    with L hL hfactor hderiv
  intro B hB
  have hf := hfactor B hB
  have hf₁ := (abs_lt.mp (hf.trans_le (min_le_left _ _))).2
  have hf₂ := (abs_lt.mp (hf.trans_le (min_le_right _ _))).1
  have hd := abs_lt.mp (hderiv B hB)
  have hLpos : 0 < L := by linarith only [hL]
  have hinvLo : 0 ≤ 1 / L := (one_div_pos.mpr hLpos).le
  have hinvHi : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL
  constructor
  · unfold relativeFactor
    exact ⟨by linarith only [hf₁], by linarith only [hf₂]⟩
  · unfold derivativeFactor
    exact ⟨by linarith only [hinvHi, hd.1], by linarith only [hinvLo, hd.2]⟩

private theorem strictAntiOn_clock_tail {ε B A : ℝ} (hA : 0 < A)
    (hderiv : ∀ L : ℝ, A ≤ L → derivativeFactor ε B L ≤ -1 / 2) :
    StrictAntiOn (price ε B) (Ici A) := by
  have hcont : ContinuousOn (price ε B) (Ici A) := by
    intro x hx
    exact (hasDerivAt_price (hA.trans_le hx)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici A) hcont ?_
  intro x hx
  have hxA : A ≤ x := interior_subset hx
  have hxpos := hA.trans_le hxA
  rw [(hasDerivAt_price hxpos).deriv]
  exact mul_neg_of_pos_of_neg (basePrice_pos hxpos)
    ((hderiv x hxA).trans_lt (by norm_num))

private theorem clock_window_bracketed_root {ε B R t : ℝ} (hR : 0 < R - 1)
    (ht : basePrice R = t) (hlo : exp (-1) < relativeFactor ε B (R - 1))
    (hhi : relativeFactor ε B (R + 1) < exp 1) :
    ∃ L ∈ Icc (R - 1) (R + 1), price ε B L = t := by
  obtain ⟨hleft, hright⟩ := price_bracket hR hlo hhi
  rw [ht] at hleft hright
  have hcont : ContinuousOn (price ε B) (Icc (R - 1) (R + 1)) := by
    intro x hx
    exact (hasDerivAt_price (hR.trans_le hx.1)).continuousAt.continuousWithinAt
  exact intermediate_value_Icc' (by linarith : R - 1 ≤ R + 1) hcont
    (show t ∈ Icc (price ε B (R + 1)) (price ε B (R - 1)) from ⟨hleft.le, hright.le⟩)

private theorem clock_window_coordinates {R L : ℝ} (hR : 2 ≤ R)
    (hL : L ∈ Icc (R - 1) (R + 1)) : 0 < L ∧ R / 2 ≤ L ∧ L ≤ 2 * R := by
  exact ⟨by linarith only [hR, hL.1], by linarith only [hR, hL.1],
    by linarith only [hR, hL.2]⟩

private theorem basePrice_clock_window {R L : ℝ} (hR : 2 ≤ R)
    (hL : L ∈ Icc (R - 1) (R + 1)) :
    (exp (-1) / 2) * basePrice R ≤ basePrice L ∧
      basePrice L ≤ (2 * exp 1) * basePrice R := by
  obtain ⟨hLpos, hhalf, hdouble⟩ := clock_window_coordinates hR hL
  have hRpos : 0 < R := by linarith only [hR]
  let N := log 2 * exp (-R)
  have hN : 0 ≤ N := (mul_pos logTwo_pos (exp_pos _)).le
  have hlow : basePrice R / 2 ≤ N / L := calc
    _ = N / (2 * R) := by
      change N / R / 2 = N / (2 * R)
      field_simp [hRpos.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left hN hLpos hdouble
  have hhigh : N / L ≤ 2 * basePrice R := calc
    _ ≤ N / (R / 2) := div_le_div_of_nonneg_left hN (by positivity) hhalf
    _ = _ := by
      change N / (R / 2) = 2 * (N / R)
      field_simp [hRpos.ne'] <;> ring
  have hExpLow : exp (-1) ≤ exp (R - L) := exp_le_exp.mpr (by linarith only [hL.2])
  have hExpHigh : exp (R - L) ≤ exp 1 := exp_le_exp.mpr (by linarith only [hL.1])
  have hshift : basePrice L = exp (R - L) * (N / L) := by
    simpa only [N, show R + (L - R) = L by ring, show -(L - R) = R - L by ring]
      using basePrice_add R (L - R)
  rw [hshift]
  constructor
  · calc
      _ = exp (-1) * (basePrice R / 2) := by ring
      _ ≤ _ := mul_le_mul hExpLow hlow
        (div_nonneg (basePrice_pos hRpos).le (by norm_num)) (exp_pos _).le
  · calc
      _ ≤ exp 1 * (2 * basePrice R) :=
        mul_le_mul hExpHigh hhigh (div_nonneg hN hLpos.le) (exp_pos _).le
      _ = _ := by ring

private def clockPerturbation (ε L : ℝ) : ℝ := exp (-(1 + ε) * L) * L ^ 4

private theorem clockPerturbation_pos {ε L : ℝ} (hL : 0 < L) :
    0 < clockPerturbation ε L :=
  mul_pos (exp_pos _) (pow_pos hL _)

private theorem clockPerturbation_window {ε R L : ℝ} (hε : 0 < ε) (hR : 2 ≤ R)
    (hL : L ∈ Icc (R - 1) (R + 1)) :
    (exp (-(1 + ε)) / 16) * clockPerturbation ε R ≤ clockPerturbation ε L ∧
      clockPerturbation ε L ≤ (16 * exp (1 + ε)) * clockPerturbation ε R := by
  obtain ⟨hLpos, hhalf, hdouble⟩ := clock_window_coordinates hR hL
  have hRpos : 0 < R := by linarith only [hR]
  have hε₁ : 0 ≤ 1 + ε := by linarith only [hε]
  have hExpLow : exp (-(1 + ε)) ≤ exp ((1 + ε) * (R - L)) := by
    apply exp_le_exp.mpr
    simpa only [mul_neg_one] using
      mul_le_mul_of_nonneg_left (show -1 ≤ R - L by linarith only [hL.2]) hε₁
  have hExpHigh : exp ((1 + ε) * (R - L)) ≤ exp (1 + ε) := by
    apply exp_le_exp.mpr
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show R - L ≤ 1 by linarith only [hL.1]) hε₁
  have hpowLow : R ^ 4 / 16 ≤ L ^ 4 := calc
    _ = (R / 2) ^ 4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hhalf 4
  have hpowHigh : L ^ 4 ≤ 16 * R ^ 4 := calc
    _ ≤ (2 * R) ^ 4 := pow_le_pow_left₀ hLpos.le hdouble 4
    _ = _ := by ring
  let E := exp (-(1 + ε) * R)
  have hE : 0 ≤ E := (exp_pos _).le
  have hshift : clockPerturbation ε L = exp ((1 + ε) * (R - L)) * (E * L ^ 4) := by
    change exp (-(1 + ε) * L) * L ^ 4 = _
    rw [show -(1 + ε) * L = (1 + ε) * (R - L) + -(1 + ε) * R by ring, exp_add, mul_assoc]
  rw [hshift]
  constructor
  · calc
      _ = exp (-(1 + ε)) * (E * (R ^ 4 / 16)) := by
        change (exp (-(1 + ε)) / 16) * (E * R ^ 4) = _
        ring
      _ ≤ _ := mul_le_mul hExpLow (mul_le_mul_of_nonneg_left hpowLow hE)
        (mul_nonneg hE (div_nonneg (pow_nonneg hRpos.le _) (by norm_num))) (exp_pos _).le
  · calc
      _ ≤ exp (1 + ε) * (E * (16 * R ^ 4)) :=
        mul_le_mul hExpHigh (mul_le_mul_of_nonneg_left hpowHigh hE)
          (mul_nonneg hE (pow_nonneg hLpos.le _)) (exp_pos _).le
      _ = _ := by
        change _ = (16 * exp (1 + ε)) * (E * R ^ 4)
        ring

private def clockSecantLower (ε : ℝ) : ℝ :=
  (exp (-(1 + ε)) / 16) / ((4 * exp 1) * log 2)

private def clockSecantUpper (ε : ℝ) : ℝ :=
  (16 * exp (1 + ε)) / ((exp (-1) / 4) * log 2)

private theorem fixedB_price_root_window_secant {ε A R B₁ B₂ L₁ L₂ t : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hR : 2 ≤ R) (hRA : A ≤ R - 1)
    (hanti : StrictAntiOn (price ε B₁) (Ici A))
    (hderiv : ∀ L : ℝ, A ≤ L →
      -2 ≤ derivativeFactor ε B₁ L ∧ derivativeFactor ε B₁ L ≤ -1 / 2)
    (hB : B₁ < B₂) (hL₁ : L₁ ∈ Icc (R - 1) (R + 1))
    (hL₂ : L₂ ∈ Icc (R - 1) (R + 1))
    (hroot₁ : price ε B₁ L₁ = t) (hroot₂ : price ε B₂ L₂ = t) :
    L₂ < L₁ ∧
      clockSecantLower ε * decay ε 5 R * (B₂ - B₁) ≤ L₁ - L₂ ∧
      L₁ - L₂ ≤ clockSecantUpper ε * decay ε 5 R * (B₂ - B₁) := by
  have hL₁A : A ≤ L₁ := hRA.trans hL₁.1
  have hL₂A : A ≤ L₂ := hRA.trans hL₂.1
  have hBpos := sub_pos.mpr hB
  have hidentity :
      price ε B₁ L₂ - price ε B₁ L₁ = (B₂ - B₁) * clockPerturbation ε L₂ := calc
    _ = price ε B₁ L₂ - price ε B₂ L₂ := by rw [hroot₁, hroot₂]
    _ = _ := by unfold price clockPerturbation; ring
  have hpricePos : 0 < price ε B₁ L₂ - price ε B₁ L₁ := by
    rw [hidentity]
    exact mul_pos hBpos (clockPerturbation_pos (hA.trans_le hL₂A))
  have horder : L₂ < L₁ := by
    apply lt_of_not_ge
    intro hle
    have h := hanti.antitoneOn (show L₁ ∈ Ici A from hL₁A)
      (show L₂ ∈ Ici A from hL₂A) hle
    exact (not_lt_of_ge h) (sub_pos.mp hpricePos)
  have hgap := sub_pos.mpr horder
  have hcont : ContinuousOn (price ε B₁) (Icc L₂ L₁) := by
    intro x hx
    exact (hasDerivAt_price (hA.trans_le (hL₂A.trans hx.1))).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hzeq⟩ := exists_hasDerivAt_eq_slope (price ε B₁)
    (fun L => basePrice L * derivativeFactor ε B₁ L) horder hcont
    (fun x hx => hasDerivAt_price (hA.trans_le (hL₂A.trans hx.1.le)))
  have hzA : A ≤ z := hL₂A.trans hz.1.le
  have hzR : z ∈ Icc (R - 1) (R + 1) :=
    ⟨hL₂.1.trans hz.1.le, hz.2.le.trans hL₁.2⟩
  let D := (-derivativeFactor ε B₁ z) * basePrice z
  have hzEq := (eq_div_iff hgap.ne').1 hzeq
  have hbalance : D * (L₁ - L₂) = clockPerturbation ε L₂ * (B₂ - B₁) := calc
    _ = -(basePrice z * derivativeFactor ε B₁ z * (L₁ - L₂)) := by dsimp only [D]; ring
    _ = -(price ε B₁ L₁ - price ε B₁ L₂) := by rw [hzEq]
    _ = price ε B₁ L₂ - price ε B₁ L₁ := by ring
    _ = _ := hidentity.trans (mul_comm _ _)
  obtain ⟨hflo, hfhi⟩ := basePrice_clock_window hR hzR
  obtain ⟨hglo, hghi⟩ := clockPerturbation_window hε hR hL₂
  obtain ⟨hdlo, hdhi⟩ := hderiv z hzA
  have hfz := basePrice_pos (hA.trans_le hzA)
  have hDlo : (exp (-1) / 4) * basePrice R ≤ D := calc
    _ = (1 / 2) * ((exp (-1) / 2) * basePrice R) := by ring
    _ ≤ (1 / 2) * basePrice z := mul_le_mul_of_nonneg_left hflo (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hdhi]) hfz.le
  have hDhi : D ≤ (4 * exp 1) * basePrice R := calc
    _ ≤ 2 * basePrice z := mul_le_mul_of_nonneg_right (by linarith only [hdlo]) hfz.le
    _ ≤ 2 * ((2 * exp 1) * basePrice R) := mul_le_mul_of_nonneg_left hfhi (by norm_num)
    _ = _ := by ring
  have hcrossLo :
      (exp (-(1 + ε)) / 16) * clockPerturbation ε R * (B₂ - B₁)
        ≤ (L₁ - L₂) * ((4 * exp 1) * basePrice R) := calc
    _ ≤ clockPerturbation ε L₂ * (B₂ - B₁) := mul_le_mul_of_nonneg_right hglo hBpos.le
    _ = D * (L₁ - L₂) := hbalance.symm
    _ ≤ ((4 * exp 1) * basePrice R) * (L₁ - L₂) := mul_le_mul_of_nonneg_right hDhi hgap.le
    _ = _ := mul_comm _ _
  have hcrossHi :
      (L₁ - L₂) * ((exp (-1) / 4) * basePrice R)
        ≤ (16 * exp (1 + ε)) * clockPerturbation ε R * (B₂ - B₁) := calc
    _ = ((exp (-1) / 4) * basePrice R) * (L₁ - L₂) := mul_comm _ _
    _ ≤ D * (L₁ - L₂) := mul_le_mul_of_nonneg_right hDlo hgap.le
    _ = _ := hbalance
    _ ≤ _ := mul_le_mul_of_nonneg_right hghi hBpos.le
  have hRpos : 0 < R := by linarith only [hR]
  have hfR := basePrice_pos hRpos
  have hscale : clockPerturbation ε R = basePrice R * (decay ε 5 R / log 2) := by
    unfold clockPerturbation basePrice decay
    rw [exp_split]
    field_simp [hRpos.ne', logTwo_pos.ne'] <;> ring
  have hnormalize (p q : ℝ) (hq : 0 < q) :
      (p * clockPerturbation ε R * (B₂ - B₁)) / (q * basePrice R) =
        (p / (q * log 2)) * decay ε 5 R * (B₂ - B₁) := by
    rw [hscale]
    field_simp [hq.ne', hfR.ne', logTwo_pos.ne'] <;> ring
  have hqLo : 0 < exp (-1) / 4 := div_pos (exp_pos _) (by norm_num)
  have hqHi : 0 < 4 * exp 1 := mul_pos (by norm_num) (exp_pos _)
  refine ⟨horder, ?_, ?_⟩
  · calc
      _ = _ := (hnormalize (exp (-(1 + ε)) / 16) (4 * exp 1) hqHi).symm
      _ ≤ _ := (div_le_iff₀ (mul_pos hqHi hfR)).2 hcrossLo
  · calc
      _ ≤ _ := (le_div_iff₀ (mul_pos hqLo hfR)).2 hcrossHi
      _ = _ := hnormalize (16 * exp (1 + ε)) (exp (-1) / 4) hqLo

/-- A single exact integer clock serves every bounded parameter interval. Above a common
positive cutoff, each late root is unique and lies within one of the zero-parameter root.
On any such interval, the oriented secants have uniform positive lower and upper bounds
at scale `exp (-ε * reference e) * reference e ^ 5`. -/
theorem exists_fixedB_integerClock_uniform_secant {ε : ℝ} (hε : 0 < ε) :
    ∃ (clock : ℝ → ℤ → ℝ) (c C : ℝ), clock 0 = reference ∧ 0 < c ∧ 0 < C ∧
      ∀ M : ℝ, ∃ A : ℝ, 0 < A ∧
        ∀ᶠ e : ℤ in atTop,
          A ≤ reference e - 1 ∧
          (∀ B : ℝ, |B| ≤ M →
            A ≤ clock B e ∧ |clock B e - reference e| ≤ 1 ∧
            price ε B (clock B e) = targetPrice e ∧
            inverseClock ε B (clock B e) = (e : ℝ) ∧
            ∀ x : ℝ, A ≤ x → price ε B x = targetPrice e → x = clock B e) ∧
          ∀ B₁ B₂ : ℝ, |B₁| ≤ M → |B₂| ≤ M → B₁ < B₂ →
            clock B₂ e < clock B₁ e ∧
            c * (exp (-ε * reference e) * reference e ^ 5) * (B₂ - B₁)
              ≤ clock B₁ e - clock B₂ e ∧
            clock B₁ e - clock B₂ e
              ≤ C * (exp (-ε * reference e) * reference e ^ 5) * (B₂ - B₁) := by
  classical
  let Good (B : ℝ) (e : ℤ) (x : ℝ) :=
    x ∈ Icc (reference e - 1) (reference e + 1) ∧ price ε B x = targetPrice e
  let clock (B : ℝ) (e : ℤ) : ℝ :=
    if B = 0 then reference e
    else if h : ∃ x, Good B e x then Classical.choose h else reference e
  have hzero : clock 0 = reference := by funext e; simp [clock]
  have hc : 0 < clockSecantLower ε :=
    div_pos (div_pos (exp_pos _) (by norm_num))
      (mul_pos (mul_pos (by norm_num) (exp_pos _)) logTwo_pos)
  have hC : 0 < clockSecantUpper ε :=
    div_pos (mul_pos (by norm_num) (exp_pos _))
      (mul_pos (div_pos (exp_pos _) (by norm_num)) logTwo_pos)
  refine ⟨clock, clockSecantLower ε, clockSecantUpper ε, hzero, hc, hC, ?_⟩
  intro M
  obtain ⟨a, ha⟩ := eventually_atTop.mp (eventually_uniform_clock_factors hε M)
  let A := max a 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right a 1)
  have htail (L B : ℝ) (hL : A ≤ L) (hB : |B| ≤ M) :=
    ha L ((le_max_left a 1).trans hL) B hB
  have hanti (B : ℝ) (hB : |B| ≤ M) : StrictAntiOn (price ε B) (Ici A) :=
    strictAntiOn_clock_tail hA (fun L hL => (htail L B hL hB).2.2)
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℤ), reference_tendsto.eventually_ge_atTop (A + 1)]
    with e he hRe
  let R := reference e
  have hRA : A ≤ R - 1 := (le_sub_iff_add_le).2 hRe
  have hRA' : A ≤ R + 1 := hRA.trans (by linarith)
  have hR : 2 ≤ R := by
    have hA₁ : 1 ≤ A := le_max_right a 1
    change A + 1 ≤ R at hRe
    linarith only [hA₁, hRe]
  have hbase : basePrice R = targetPrice e :=
    (Classical.choose_spec (exists_reference e)).2 he
  have hsol (B : ℝ) (hB : |B| ≤ M) : Good B e (clock B e) := by
    by_cases hBzero : B = 0
    · subst B
      rw [hzero]
      exact ⟨⟨by linarith, by linarith⟩, reference_price ε he⟩
    · have hex : ∃ x, Good B e x :=
        clock_window_bracketed_root (hA.trans_le hRA) hbase
          (htail (R - 1) B hRA hB).1.1 (htail (R + 1) B hRA' hB).1.2
      simpa only [clock, if_neg hBzero, dif_pos hex] using Classical.choose_spec hex
  refine ⟨hRA, ?_, ?_⟩
  · intro B hB
    have h := hsol B hB
    have hwin : clock B e ∈ Icc (R - 1) (R + 1) := h.1
    have hlarge : A ≤ clock B e := hRA.trans hwin.1
    have hpos : 0 < price ε B (clock B e) := by
      rw [h.2]
      exact targetPrice_pos he
    refine ⟨hlarge, abs_le.mpr ⟨?_, ?_⟩, h.2, (inverseClock_eq_iff he hpos).2 h.2, ?_⟩
    · change -1 ≤ clock B e - R
      linarith only [hwin.1]
    · change clock B e - R ≤ 1
      linarith only [hwin.2]
    · intro x hx hEq
      exact (hanti B hB).injOn hx hlarge (hEq.trans h.2.symm)
  · intro B₁ B₂ hB₁ hB₂ hB
    have h₁ := hsol B₁ hB₁
    have h₂ := hsol B₂ hB₂
    exact fixedB_price_root_window_secant hε hA hR hRA (hanti B₁ hB₁)
      (fun L hL => (htail L B₁ hL hB₁).2) hB h₁.1 h₂.1 h₁.2 h₂.2

end D5.S3.Arith.Robin.PriceRecord.FixedBIntegerClock
