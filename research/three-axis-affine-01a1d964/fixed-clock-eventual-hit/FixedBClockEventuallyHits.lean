import D5.S3.Arith.Robin.PriceRecord.ActualModeThreeFloorBudgetTransport
import D5.S3.Arith.Robin.PriceRecord.FirstAxisStripBorelCantelli
import D5.S3.Arith.Robin.PriceRecord.FixedBClockSummable
import D5.S3.Arith.Robin.PriceRecord.LiteralSecondCutoffPhaseSecant
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic

/-! The exact fixed-perturbation clock and the eventual hit of the literal three-axis box. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.FixedBClockEventuallyHits

open Real Set Filter MeasureTheory
open scoped Topology BigOperators
open D5.S3.Arith.Robin.PriceRecord.ActualModeThreeFloorBudgetTransport
open D5.S3.Arith.Robin.PriceRecord.ActualTwoFourCutoffCurvature (d actual_root_equation)
open D5.S3.Arith.Robin.PriceRecord.FirstAxisStripBorelCantelli
open D5.S3.Arith.Robin.PriceRecord.FixedBClockSummable
open D5.S3.Arith.Robin.PriceRecord.FixedBIntegerClock
open D5.S3.Arith.Robin.PriceRecord.LiteralSecondCutoffPhaseSecant
  (secondOffset secondOffset_tendsto secondPhase literal_second_cutoff_phase_secant)

private theorem width_lower {ε ζ R L : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) (hR : 2 ≤ R)
    (hnear : |L - R| ≤ 1) (hd : 0 < d 2 (exp L)) (hd₁ : d 2 (exp L) ≤ 1) :
    (ζ * exp (-ε) / 128) * (exp (-ε * R) * R ^ 5) ≤
      ζ * exp (-(ε * L)) * L ^ 5 / (4 * d 2 (exp L)) := by
  have hR₀ : 0 ≤ R := by linarith
  have hhalf : R / 2 ≤ L := by linarith only [hR, (abs_le.mp hnear).1]
  have hp := pow_le_pow_left₀ (show 0 ≤ R / 2 by positivity) hhalf 5
  have he : exp (-ε) * exp (-ε * R) ≤ exp (-(ε * L)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hnear).2 hε.le
    linarith only [h]
  apply (le_div_iff₀ (show 0 < 4 * d 2 (exp L) by positivity)).2
  calc
    _ ≤ ((ζ * exp (-ε) / 128) * (exp (-ε * R) * R ^ 5)) * 4 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hd₁ (show (0 : ℝ) ≤ 4 by norm_num)
    _ = ζ * (exp (-ε) * exp (-ε * R)) * (R / 2) ^ 5 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left he hζ.le) hp (by positivity) (by positivity)

/-- On each compact parameter interval, almost every fixed perturbation has a hit
at every sufficiently large natural height of the exact integer clock. -/
theorem exists_fixedB_integerClock_ae_eventually_hits
    {β κ ζ : ℝ} (hβ : 37 / 50 ≤ β ∧ β < 3 / 4) (hκζ : 0 < κ * ζ) (hζ : 0 < ζ) :
    ∃ clock : ℝ → ℤ → ℝ, clock 0 = reference ∧
      ∀ a b : ℝ, a ≤ b → ∀ᵐ B ∂(volume.restrict (Icc a b)),
        ∀ᶠ e : ℕ in atTop,
          let X := exp (clock B (e : ℤ))
          let L := log X
          let N := boxSizes β (κ * ζ) (clock 0 (e : ℤ))
          let θ := coordinates X
          let w := ζ * exp (-((3 / 2 - 2 * β) * L)) * L ^ 5 / (4 * d 2 X)
          let t := log 2 / d 2 X - 2 * w
          price (3 / 2 - 2 * β) B L = targetPrice (e : ℤ) ∧
          inverseClock (3 / 2 - 2 * β) B L = ((e : ℤ) : ℝ) ∧
          ∃ (v : Fin 3 → ℤ) (m : ℤ),
            (∀ i, N i ≤ v i ∧ v i ≤ 2 * N i) ∧
            t < (∑ i, (v i : ℝ) * θ i) - (m : ℝ) ∧
            (∑ i, (v i : ℝ) * θ i) - (m : ℝ) < t + w := by
  classical
  let ε : ℝ := 3 / 2 - 2 * β
  let γ : ℝ := 1 / 15 - 2 * ε
  have hε : 0 < ε := by dsimp [ε]; linarith only [hβ.2]
  have hγmin : (2 / 75 : ℝ) ≤ γ := by dsimp [γ, ε]; linarith only [hβ.1]
  have hγ : 0 < γ := (by norm_num : (0 : ℝ) < 2 / 75).trans_le hγmin
  obtain ⟨clock, lower, upper, hzero, hlower, hupper, hclock⟩ :=
    exists_fixedB_integerClock_uniform_secant hε
  obtain ⟨floorClock, hfloor⟩ := exists_fixed_clock_box_miss_obstruction hβ hκζ hζ
  refine ⟨clock, hzero, ?_⟩
  intro a b hab
  let M := |a| + |b|
  have hM : 0 ≤ M := add_nonneg (abs_nonneg a) (abs_nonneg b)
  have hMB {B : ℝ} (hB : B ∈ Icc a b) : |B| ≤ M := by
    apply abs_le.mpr
    have hleft := (abs_le.mp (le_refl |a|)).1
    have hright := (abs_le.mp (le_refl |b|)).2
    exact ⟨by dsimp [M]; linarith only [hleft, hB.1, abs_nonneg b],
      by dsimp [M]; linarith only [hright, hB.2, abs_nonneg a]⟩
  obtain ⟨A, _, hclockTail⟩ := hclock M
  -- The two choices agree on a pointwise tail, including at the budget parameter zero.
  have hsame (B : ℝ) (hB : |B| ≤ M) :
      ∀ᶠ e : ℤ in atTop, floorClock B e = clock B e := by
    obtain ⟨hRise, hOld⟩ := hfloor B
    filter_upwards [hclockTail, hRise.eventually_ge_atTop A, hOld] with e hNew hA hOld
    exact (hNew.2.1 B hB).2.2.2.2 (floorClock B e) hA
      (by simpa only [log_exp] using hOld.1)
  let R (e : ℕ) := reference (e : ℤ)
  let σ (e : ℕ) := exp (-ε * R e) * R e ^ 5
  let cWidth := ζ * exp (-ε) / 128
  let H (e : ℕ) := Nat.ceil (1 / (cWidth * σ e))
  let K := transportConstant (κ * ζ) * exp (1 / 15)
  let r (e : ℕ) := K * exp (-(R e / 15))
  let majorant (e : ℕ) := K * exp (-γ * R e)
  let f (e : ℕ) (B : ℝ) := secondPhase (clock B (e : ℤ))
  let strip (e : ℕ) (B : ℝ) : Prop :=
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ H e ∧ ∃ p : ℤ, |(h : ℝ) * f e B - p| ≤ r e
  have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hcWidth : 0 < cWidth := by dsimp [cWidth]; positivity
  have hK : 0 ≤ K := by dsimp [K, transportConstant]; positivity
  have hR₀ (e : ℕ) : 0 < R e := reference_pos _
  have hσ₀ (e : ℕ) : 0 < σ e := mul_pos (exp_pos _) (pow_pos (hR₀ e) _)
  have hRT : Tendsto R atTop atTop := reference_tendsto.comp tendsto_natCast_atTop_atTop
  have hσT : Tendsto σ atTop (𝓝 0) := by
    have hDecay : Tendsto (fun x : ℝ => exp (-ε * x) * x ^ 5) atTop (𝓝 0) := by
      refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 : ℕ) ε hε).congr fun x => ?_
      simp only [Real.rpow_natCast, mul_comm]
    exact hDecay.comp hRT
  have hsum : Summable majorant := by
    simpa only [majorant, R] using (summable_exp_reference hγ).mul_left K
  have hnonneg (e : ℕ) : 0 ≤ majorant e := mul_nonneg hK (exp_pos _).le
  let c := (1 / (2 * log 2)) * lower
  let C := (2 / log 2) * upper
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hzeroStrip : volume {B : ℝ | ∃ᶠ e : ℕ in atTop, B ∈ Icc a b ∧ strip e B} = 0 := by
    refine volume_frequently_integer_strips_eq_zero hab hc hC
      (show 0 ≤ 1 / cWidth + 1 by positivity) hK f σ r majorant H hsum hnonneg ?_
    filter_upwards [hRT.eventually_ge_atTop (1 : ℝ),
      hσT.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)),
      hRT.eventually literal_second_cutoff_phase_secant, hclockTail.natCast_atTop]
      with e hR hσ hPhase hClock
    have hr : 0 ≤ r e := mul_nonneg hK (exp_pos _).le
    have hrmax : r e ≤ K := calc
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left
        (exp_le_one_iff.mpr (by linarith only [hR])) hK
      _ = _ := mul_one _
    have hH : (H e : ℝ) * σ e ≤ 1 / cWidth + 1 := calc
      _ ≤ (1 / (cWidth * σ e) + 1) * σ e :=
        mul_le_mul_of_nonneg_right
          (Nat.ceil_lt_add_one (one_div_pos.mpr (mul_pos hcWidth (hσ₀ e))).le).le (hσ₀ e).le
      _ = 1 / cWidth + σ e := by field_simp [hcWidth.ne', (hσ₀ e).ne'] <;> ring
      _ ≤ _ := add_le_add_left hσ.le _
    have hE : exp (-γ * R e) * exp (-ε * R e) ^ 2 = exp (-(R e / 15)) := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      dsimp only [γ]
      ring
    have hrmaj : r e ≤ majorant e * σ e ^ 2 := calc
      _ ≤ r e * R e ^ 10 := le_mul_of_one_le_right hr
        (by simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hR 10)
      _ = majorant e * σ e ^ 2 := by
        dsimp only [r, majorant, σ]
        rw [← hE]
        ring
    refine ⟨hσ₀ e, hr, hrmax, hH, hrmaj, ?_⟩
    intro x y hx hy hxy
    rcases lt_or_eq_of_le hxy with hxy | rfl
    · obtain ⟨horder, hlow, hhigh⟩ := hClock.2.2 x y (hMB hx) (hMB hy) hxy
      have hnearX := abs_le.mp
        (show |clock x (e : ℤ) - R e| ≤ 1 from (hClock.2.1 x (hMB hx)).2.1)
      have hnearY := abs_le.mp
        (show |clock y (e : ℤ) - R e| ≤ 1 from (hClock.2.1 y (hMB hy)).2.1)
      have hY : R e - 1 ≤ clock y (e : ℤ) := by linarith only [hnearY.1]
      have hX : clock x (e : ℤ) ≤ R e + 1 := by linarith only [hnearX.2]
      have hdif := sub_pos.mpr horder
      obtain ⟨hPhaseLo, hPhaseHi⟩ :=
        hPhase (clock y (e : ℤ)) (clock x (e : ℤ)) hY horder hX
      refine ⟨?_, ?_⟩
      · calc
          _ = (1 / (2 * log 2)) * (lower * σ e * (y - x)) := by dsimp [c]; ring
          _ ≤ (1 / (2 * log 2)) * (clock x (e : ℤ) - clock y (e : ℤ)) :=
            mul_le_mul_of_nonneg_left (show lower * σ e * (y - x) ≤ _ from hlow) (by positivity)
          _ ≤ _ := (le_div_iff₀ hdif).mp hPhaseLo
      · calc
          _ ≤ (2 / log 2) * (clock x (e : ℤ) - clock y (e : ℤ)) :=
            (div_le_iff₀ hdif).mp hPhaseHi
          _ ≤ (2 / log 2) * (upper * σ e * (y - x)) :=
            mul_le_mul_of_nonneg_left (show _ ≤ upper * σ e * (y - x) from hhigh) (by positivity)
          _ = _ := by dsimp [C]; ring
    · simp
  have hAvoid : ∀ᵐ B : ℝ ∂volume, ¬ (∃ᶠ e : ℕ in atTop, B ∈ Icc a b ∧ strip e B) :=
    ae_iff.mpr (by simpa only [not_not] using hzeroStrip)
  apply (ae_restrict_iff' measurableSet_Icc).2
  filter_upwards [hAvoid] with B hB
  intro hBI
  have hNoStrip : ∀ᶠ e : ℕ in atTop, ¬ strip e B :=
    (not_frequently.mp hB).mono (fun _ hBad hs => hBad ⟨hBI, hs⟩)
  obtain ⟨hRise, hOld⟩ := hfloor B
  have hOffsetPos :=
    (tendsto_exp_atTop.comp hRise).eventually (actual_root_equation (j := 2) (by norm_num))
  have hOffsetLt := (secondOffset_tendsto.comp hRise).eventually
    (eventually_lt_nhds (log_two_lt_d9.trans (by norm_num) : log (2 : ℝ) < 1))
  have hEqB := hsame B (hMB hBI)
  have hEqZero := hsame 0 (by simpa only [abs_zero] using hM)
  filter_upwards [hNoStrip, hclockTail.natCast_atTop, hOld.natCast_atTop,
    hEqB.natCast_atTop, hEqZero.natCast_atTop, hOffsetPos.natCast_atTop, hOffsetLt.natCast_atTop,
    hRT.eventually_ge_atTop (3 : ℝ), hRT.eventually_ge_atTop (2 + 2 / (κ * ζ))]
    with e hNo hClock hOld hEq hEq0 hd hd₁ hR hRκ
  dsimp only
  obtain ⟨_, hnear, hprice, hinverse, _⟩ := hClock.2.1 B (hMB hBI)
  refine ⟨by simpa only [log_exp] using hprice, by simpa only [log_exp] using hinverse, ?_⟩
  by_contra hmiss
  have hLabel := hOld.2.2
  rw [hEq, hEq0] at hLabel
  obtain ⟨Q, hQ⟩ := hLabel hmiss
  let L := clock B (e : ℤ)
  let X := exp L
  let w := ζ * exp (-(ε * log X)) * (log X) ^ 5 / (4 * d 2 X)
  have hnearL : |L - R e| ≤ 1 := hnear
  have hd₂ : 0 < d 2 X := by simpa only [hEq] using hd.1
  have hd₂₁ : d 2 X ≤ 1 := by
    simpa only [hEq, secondOffset] using hd₁.le
  have hwlow : cWidth * σ e ≤ w := by
    simpa only [X, log_exp] using
      width_lower hε hζ (show 2 ≤ R e by linarith only [hR]) hnearL hd₂ hd₂₁
  have hL2 : 2 ≤ log X := by
    change 2 ≤ log (exp L)
    rw [log_exp]
    linarith only [hR, (abs_le.mp hnearL).1]
  have hLκ : 1 + 2 / (κ * ζ) ≤ log X := by
    change 1 + 2 / (κ * ζ) ≤ log (exp L)
    rw [log_exp]
    linarith only [hRκ, (abs_le.mp hnearL).1]
  have hnearLog : |log X - R e| ≤ 1 := by simpa only [X, log_exp] using hnearL
  have hpadded := Q.joint_bound
  rw [hzero] at hpadded
  have herror := (floor_budget_errors hβ hκζ hL2 hLκ hnearLog hpadded).1
  have hrad : transportConstant (κ * ζ) * exp (-(log X / 15)) ≤ r e := calc
    _ ≤ transportConstant (κ * ζ) * exp (1 / 15 + -(R e / 15)) := by
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) _
      · linarith only [(abs_le.mp hnearLog).1]
      · unfold transportConstant
        positivity
    _ = r e := by
      rw [exp_add]
      dsimp only [r, K]
      ring
  have hNatPos : 1 ≤ Q.h.toNat := by
    have hp := Q.positive
    omega
  have hhInt : (Q.h.toNat : ℤ) = Q.h :=
    Int.toNat_of_nonneg ((by norm_num : (0 : ℤ) ≤ 1).trans Q.positive)
  have hhReal : (Q.h.toNat : ℝ) = (Q.h : ℝ) := calc
    _ = ((Q.h.toNat : ℤ) : ℝ) := (Int.cast_natCast _).symm
    _ = _ := congrArg (fun n : ℤ => (n : ℝ)) hhInt
  have hNatLe : Q.h.toNat ≤ H e := by
    have hwpos := mul_pos hcWidth (hσ₀ e)
    have hh : (Q.h.toNat : ℝ) ≤ (H e : ℝ) := by
      rw [hhReal]
      exact hQ.2.2.2.2.trans
        ((one_div_le_one_div_of_le hwpos hwlow).trans (Nat.le_ceil _))
    exact_mod_cast hh
  apply hNo
  refine ⟨Q.h.toNat, hNatPos, hNatLe, Q.p 0, ?_⟩
  rw [hhReal]
  simpa only [f, secondPhase, secondOffset, X, log_exp] using herror.trans hrad

end D5.S3.Arith.Robin.PriceRecord.FixedBClockEventuallyHits
