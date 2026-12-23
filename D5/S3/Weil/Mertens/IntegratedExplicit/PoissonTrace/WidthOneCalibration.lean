/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/WidthOneCalibration
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/WidthOneCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact spectral calibration of three delays for the width-one Poisson clock. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelLocalPositivity
import D5.S3.Arith.GoldenResource.RobinRationalBasis
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
import D5.S3.Weil.ZeroData.ActualHeightFourteen
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import D5.S3.Weil.Mertens.IntegratedExplicit.RHSharpActualEnvelope
/-! The width-one clock retains every zero occurrence with its analytic multiplicity.
The width-half explicit formula and a lower bound on the actual ordinates give
rational enclosures for the three calibrated delays at width one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.Weil.Mertens.IntegratedExplicit
open D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelLocalPositivity
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass_split)
open D5.S3.Arith.GoldenResource.RobinRationalBasis
open D5.S3.Arith.Robin.CompleteMertensPeak
open scoped BigOperators

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration

private theorem log_two_pi_enclosure : 1.83787705 < Real.log (2 * Real.pi) ∧
    Real.log (2 * Real.pi) < 1.83787708 := by
  let a : ℝ := 6.28318530
  let b : ℝ := 6.28318532
  have ha : a < 2*Real.pi := by dsimp [a]; linarith [Real.pi_gt_d20]
  have hb : 2*Real.pi < b := by dsimp [b]; linarith [Real.pi_lt_d20]
  apply log_interval_bounds (by norm_num [a]) ha hb
  · apply (rational_log_bounds a (a/4) 1.83787705 1.83787708 2 10
      (by norm_num [a]) (by decide) (by norm_num [a]) (by norm_num [a]) ?_).1
    norm_num [a, atanhPartial, Finset.sum_range_succ]
  · apply (rational_log_bounds b (b/4) 1.83787705 1.83787708 2 10
      (by norm_num [b]) (by decide) (by norm_num [b]) (by norm_num [b]) ?_).2
    norm_num [b, atanhPartial, Finset.sum_range_succ]

private theorem base_mass_enclosure : 0.046191 < K 0 ∧ K 0 < 0.046193 := by
  have eq : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_ne_zero
  rw [K_zero, firstLiMass_split]
  have lg := log_two_pi_enclosure
  have l2 := log_two_decimal_bounds
  have gam := eulerMascheroni_decimal_bounds
  constructor <;> linarith only [eq, lg.1, lg.2, l2.1, l2.2, gam.1, gam.2]

private theorem K_eq_closed {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ Real.log 2) :
    K t = Real.exp (-t/2) * (Real.exp t * (1 + Real.eulerMascheroniConstant - t) -
      Real.log (2*Real.pi) + trivialT t) := by
  rcases lt_or_eq_of_le ht2 with lt | eq
  · exact K_eq_local ht lt
  subst t
  have he : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hPart : mangoldtPart 2 = 0 := by
    rw [mangoldtPart_eq_range (by norm_num : (0:ℝ) ≤ 2) (N := 3) (by norm_num)]
    norm_num [Finset.sum_range_succ, mangoldtRamp]
  rw [K, abs_of_nonneg ht, U_eq_complete_ramps (Real.exp_nonneg _), he, hPart]
  ring

private theorem tail_bracket {z : ℝ} (hz : 0 ≤ z) (hzOne : z < 1)
    {l u : ℝ} (hl₀ : 0 ≤ l) (hl : l ≤ z) (hu : z ≤ u) (hu1 : u < 1) :
    let T := fun i : ℕ => trivialCoeff i * z^(i+1)
    (∑ i ∈ Finset.range 16, trivialCoeff i*l^(i+1)) ≤ ∑' i, T i ∧
    (∑' i, T i) ≤ (∑ i ∈ Finset.range 16, trivialCoeff i*u^(i+1)) +
      (1/1190 : ℝ)*u^17/(1-u) := by
  dsimp only
  let T := fun i : ℕ => trivialCoeff i*z^(i+1)
  have hu₀ : 0 ≤ u := hz.trans hu
  have hcoef (i : ℕ) : trivialCoeff i ≤ 1 := by
    unfold trivialCoeff
    apply (div_le_one (by positivity)).2
    nlinarith only [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i : ℝ)]
  have htailCoeff (i : ℕ) : trivialCoeff (i+16) ≤ 1/1190 := by
    unfold trivialCoeff
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 1190)]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i : ℝ)]
  have sumZ : Summable (fun i : ℕ => z^i) := summable_geometric_of_lt_one hz hzOne
  have sumT : Summable T := by
    apply ((summable_nat_add_iff 1).2 sumZ).of_nonneg_of_le
    · intro i
      exact mul_nonneg (trivialCoeff_nonneg i) (pow_nonneg hz _)
    · intro i
      exact mul_le_of_le_one_left (pow_nonneg hz _) (hcoef i)
  have split := sumT.sum_add_tsum_nat_add 16
  rw [← split]
  constructor
  · have pref : (∑ i ∈ Finset.range 16, trivialCoeff i*l^(i+1)) ≤
        ∑ i ∈ Finset.range 16, T i :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl₀ hl _) (trivialCoeff_nonneg i))
    exact pref.trans (le_add_of_nonneg_right (tsum_nonneg
      (fun i => mul_nonneg (trivialCoeff_nonneg _) (pow_nonneg hz _))))
  · apply add_le_add
    · exact Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hu _) (trivialCoeff_nonneg i))
    · have h : ∀ i : ℕ, T (i+16) ≤ ((1/1190 : ℝ)*u^17)*u^i := by
        intro i
        dsimp [T]
        calc
          _ ≤ (1/1190 : ℝ) * u^(i+16+1) :=
            mul_le_mul (htailCoeff i) (pow_le_pow_left₀ hz hu _) (pow_nonneg hz _) (by norm_num)
          _ = _ := by rw [show i+16+1 = 17+i by omega, pow_add]; ring
      have sm := ((summable_geometric_of_lt_one hu₀ hu1).mul_left ((1/1190:ℝ)*u^17))
      have bound := ((summable_nat_add_iff 16).2 sumT).tsum_le_tsum h sm
      rw [tsum_mul_left, tsum_geometric_of_lt_one hu₀ hu1, ← div_eq_mul_inv] at bound
      exact bound

private theorem exp_neg_sixth_enclosure :
    0.8908987181 < Real.exp (-Real.log 2 / 6) ∧
    Real.exp (-Real.log 2 / 6) < 0.8908987182 := by
  let z := Real.exp (-Real.log 2 / 6)
  have hz : 0 < z := Real.exp_pos _
  have hpow : z ^ 6 = 1/2 := by
    rw [show z ^ 6 = Real.exp (6 * (-Real.log 2 / 6)) by
      dsimp only [z]
      rw [← Real.exp_nat_mul]
      norm_num,
      show 6 * (-Real.log 2 / 6) = -Real.log 2 by ring, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  constructor
  · by_contra! h
    have hh := pow_le_pow_left₀ hz.le h 6
    rw [hpow] at hh
    norm_num at hh
  · by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.8908987182) h 6
    rw [hpow] at hh
    norm_num at hh


private theorem trivialT_bracket {t l u : ℝ} (ht : 0 < t)
    (hl₀ : 0 ≤ l) (hl : l ≤ Real.exp (-2*t)) (hu : Real.exp (-2*t) ≤ u) (hu1 : u < 1) :
    (∑ i ∈ Finset.range 16, trivialCoeff i*l^(i+1)) ≤ trivialT t ∧
    trivialT t ≤ (∑ i ∈ Finset.range 16, trivialCoeff i*u^(i+1)) +
      (1/1190 : ℝ)*u^17/(1-u) := by
  unfold trivialT
  have ex : ∀ i : ℕ, Real.exp (-(2*((i:ℝ)+1))*t) = (Real.exp (-2*t))^(i+1) := by
    intro i
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp_rw [ex]
  exact tail_bracket (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) hl₀ hl hu hu1

private theorem kernel_bracket {t a b lo hi tlo thi : ℝ}
    (ht : 0 ≤ t) (ht₂ : t ≤ Real.log 2)
    (ha₀ : 0 < a) (ha : a ≤ Real.exp (-t/2)) (hb : Real.exp (-t/2) ≤ b)
    (hlo : tlo ≤ t) (hhi : t ≤ thi) (hl₀ : 0 ≤ lo)
    (hTriv₁ : lo ≤ trivialT t) (hTriv₂ : trivialT t ≤ hi) :
    (1 + 0.5772155 - thi)/b - b*1.83787708 + a*lo ≤ K t ∧
    K t ≤ (1 + 0.5772161 - tlo)/a - a*1.83787705 + b*hi := by
  let x := Real.exp (-t/2)
  have hx₀ : 0 < x := Real.exp_pos _
  have hb₀ : 0 < b := hx₀.trans_le hb
  have xpow : x * x * Real.exp t = 1 := by
    dsimp [x]
    rw [← Real.exp_add, ← Real.exp_add,
      show -t/2 + -t/2 + t = 0 by ring, Real.exp_zero]
  have rearrange : K t = (1+Real.eulerMascheroniConstant-t)/x -
      x*Real.log (2*Real.pi) + x*trivialT t := by
    rw [K_eq_closed ht ht₂]
    change x * _ = _
    field_simp [hx₀.ne']
    linear_combination (1+Real.eulerMascheroniConstant-t)*xpow
  rw [rearrange]
  have eLo : 1 + (0.5772155:ℝ)-thi ≤ 1+Real.eulerMascheroniConstant-t := by
    linarith only [eulerMascheroni_decimal_bounds.1, hhi]
  have eHi : 1+Real.eulerMascheroniConstant-t ≤ 1+(0.5772161:ℝ)-tlo := by
    linarith only [eulerMascheroni_decimal_bounds.2, hlo]
  have Ee₀ : 0 ≤ 1+Real.eulerMascheroniConstant-t := by
    linarith only [ht₂, log_two_decimal_bounds.2, eulerMascheroni_decimal_bounds.1]
  have qL : (1+0.5772155-thi)/b ≤ (1+Real.eulerMascheroniConstant-t)/x :=
    (div_le_div_of_nonneg_right eLo hb₀.le).trans (div_le_div_of_nonneg_left Ee₀ hx₀ hb)
  have qU : (1+Real.eulerMascheroniConstant-t)/x ≤ (1+0.5772161-tlo)/a :=
    (div_le_div_of_nonneg_left Ee₀ ha₀ ha).trans (div_le_div_of_nonneg_right eHi ha₀.le)
  have pL : a*(1.83787705:ℝ) ≤ x*Real.log (2*Real.pi) :=
    mul_le_mul ha log_two_pi_enclosure.1.le (by norm_num) hx₀.le
  have pU : x*Real.log (2*Real.pi) ≤ b*1.83787708 :=
    mul_le_mul hb log_two_pi_enclosure.2.le (by linarith only [log_two_pi_enclosure.1]) hb₀.le
  have trL : a*lo ≤ x*trivialT t := mul_le_mul ha hTriv₁ hl₀ hx₀.le
  have trU : x*trivialT t ≤ b*hi :=
    mul_le_mul hb hTriv₂ (hl₀.trans hTriv₁) hb₀.le
  exact ⟨by linarith only [qL,pU,trL], by linarith only [qU,pL,trU]⟩

private theorem exp_scales (k : ℕ) :
    Real.exp (-((k:ℝ)*(Real.log 2/3))/2) = (Real.exp (-Real.log 2/6))^k := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem exp_four_fold (t : ℝ) : Real.exp (-2*t) = (Real.exp (-t/2))^4 := by
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

set_option maxHeartbeats 3000000 in
private theorem actual_base_three_intervals :
    let t := Real.log 2/3
    (-0.13814 ≤ K t / K 0 ∧ K t / K 0 ≤ -0.13808) ∧
    (0.14149 ≤ K (2*t) / K 0 ∧ K (2*t) / K 0 ≤ 0.14154) ∧
    (-0.37525 ≤ K (3*t) / K 0 ∧ K (3*t) / K 0 ≤ -0.37518) := by
  let t := Real.log 2/3
  have m := base_mass_enclosure
  have hbase := exp_neg_sixth_enclosure
  have log2 := log_two_decimal_bounds
  have t₀ : 0 < t := by dsimp [t]; linarith only [log2.1]
  change (-0.13814 ≤ K t / K 0 ∧ K t / K 0 ≤ -0.13808) ∧
    (0.14149 ≤ K (2*t) / K 0 ∧ K (2*t) / K 0 ≤ 0.14154) ∧
    (-0.37525 ≤ K (3*t) / K 0 ∧ K (3*t) / K 0 ≤ -0.37518)
  refine ⟨?_, ?_, ?_⟩
  · have hx : 0.890898718 ≤ Real.exp (-t/2) ∧ Real.exp (-t/2) ≤ 0.890898719 := by
      have hx := exp_scales 1
      norm_num [t] at hx
      dsimp [t]
      rw [hx]
      exact ⟨(show (0.890898718:ℝ) ≤ 0.8908987181 by norm_num).trans hbase.1.le,
        hbase.2.le.trans (by norm_num)⟩
    have hT := trivialT_bracket (t := t) (l := 0.62996052) (u := 0.62996053)
      (by linarith only [t₀]) (by norm_num)
      (by
        rw [exp_four_fold]
        exact (show (0.62996052:ℝ) ≤ (0.890898718:ℝ)^4 by norm_num).trans
          (pow_le_pow_left₀ (by norm_num) hx.1 4))
      (by rw [exp_four_fold]; exact (pow_le_pow_left₀ (by positivity) hx.2 4).trans (by norm_num))
      (by norm_num)
    have tlo : 0.2310490600 ≤ t := by dsimp [t]; linarith only [log2.1]
    have thi : t ≤ 0.2310490604 := by dsimp [t]; linarith only [log2.2]
    have hTL : 0.1346518 ≤ trivialT t := by
      refine le_trans ?_ hT.1
      norm_num [trivialCoeff, Finset.sum_range_succ]
    have hTU : trivialT t ≤ 0.1346528 := by
      refine hT.2.trans ?_
      norm_num [trivialCoeff, Finset.sum_range_succ]
    have hb := kernel_bracket (by linarith only [t₀] : 0 ≤ t)
      (by dsimp [t]; linarith only [log2.1]) (by norm_num) hx.1 hx.2 tlo thi
      (by norm_num) hTL hTU
    norm_num at hb
    constructor
    · apply (le_div_iff₀ K_zero_pos).2
      linarith only [hb.1, m.1, m.2]
    · apply (div_le_iff₀ K_zero_pos).2
      linarith only [hb.2, m.1, m.2]
  · have hx : 0.793700525 ≤ Real.exp (-(2*t)/2) ∧ Real.exp (-(2*t)/2) ≤ 0.793700527 := by
      have hx := exp_scales 2
      norm_num [t] at hx
      dsimp [t]
      rw [hx]
      exact ⟨(show (0.793700525:ℝ) ≤ (0.8908987181:ℝ)^2 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hbase.1.le 2),
        (pow_le_pow_left₀ (by positivity) hbase.2.le 2).trans (by norm_num)⟩
    have hT := trivialT_bracket (t := (2*t)) (l := 0.39685026) (u := 0.39685027)
      (by linarith only [t₀]) (by norm_num)
      (by
        rw [exp_four_fold]
        exact (show (0.39685026:ℝ) ≤ (0.793700525:ℝ)^4 by norm_num).trans
          (pow_le_pow_left₀ (by norm_num) hx.1 4))
      (by rw [exp_four_fold]; exact (pow_le_pow_left₀ (by positivity) hx.2 4).trans (by norm_num))
      (by norm_num)
    have tlo : 0.4620981200 ≤ (2*t) := by dsimp [t]; linarith only [log2.1]
    have thi : (2*t) ≤ 0.4620981206 := by dsimp [t]; linarith only [log2.2]
    have hTL : 0.07597402 ≤ trivialT (2*t) := by
      refine le_trans ?_ hT.1
      norm_num [trivialCoeff, Finset.sum_range_succ]
    have hTU : trivialT (2*t) ≤ 0.07597404 := by
      refine hT.2.trans ?_
      norm_num [trivialCoeff, Finset.sum_range_succ]
    have hb := kernel_bracket (by linarith only [t₀] : 0 ≤ (2*t))
      (by dsimp [t]; linarith only [log2.1]) (by norm_num) hx.1 hx.2 tlo thi
      (by norm_num) hTL hTU
    norm_num at hb
    constructor
    · apply (le_div_iff₀ K_zero_pos).2
      linarith only [hb.1, m.1, m.2]
    · apply (div_le_iff₀ K_zero_pos).2
      linarith only [hb.2, m.1, m.2]
  · have hx : 0.707106781 ≤ Real.exp (-(3*t)/2) ∧ Real.exp (-(3*t)/2) ≤ 0.707106782 := by
      have hx := exp_scales 3
      norm_num [t] at hx
      dsimp [t]
      rw [hx]
      exact ⟨(show (0.707106781:ℝ) ≤ (0.8908987181:ℝ)^3 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hbase.1.le 3),
        (pow_le_pow_left₀ (by positivity) hbase.2.le 3).trans (by norm_num)⟩
    have hT := trivialT_bracket (t := (3*t)) (l := 0.249999998) (u := 0.250000002)
      (by linarith only [t₀]) (by norm_num)
      (by
        rw [exp_four_fold]
        exact (show (0.249999998:ℝ) ≤ (0.707106781:ℝ)^4 by norm_num).trans
          (pow_le_pow_left₀ (by norm_num) hx.1 4))
      (by rw [exp_four_fold]; exact (pow_le_pow_left₀ (by positivity) hx.2 4).trans (by norm_num))
      (by norm_num)
    have tlo : 0.6931471803 ≤ (3*t) := by dsimp [t]; linarith only [log2.1]
    have thi : (3*t) ≤ 0.6931471808 := by dsimp [t]; linarith only [log2.2]
    have hTL : 0.04522874 ≤ trivialT (3*t) := by
      refine le_trans ?_ hT.1
      norm_num [trivialCoeff, Finset.sum_range_succ]
    have hTU : trivialT (3*t) ≤ 0.04522876 := by
      refine hT.2.trans ?_
      norm_num [trivialCoeff, Finset.sum_range_succ]
    have hb := kernel_bracket (by linarith only [t₀] : 0 ≤ (3*t))
      (by dsimp [t]; linarith only [log2.1]) (by norm_num) hx.1 hx.2 tlo thi
      (by norm_num) hTL hTU
    norm_num at hb
    constructor
    · apply (le_div_iff₀ K_zero_pos).2
      linarith only [hb.1, m.1, m.2]
    · apply (div_le_iff₀ K_zero_pos).2
      linarith only [hb.2, m.1, m.2]

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration

open D5.S3.Weil.Mertens.IntegratedExplicit
open PoissonTrace.ActualPoissonWidth PoissonTrace.ActualPoissonClockPeriods
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
  (actual_height_gt_fourteen actualZero actualData actualOccurrenceEquiv)
open scoped BigOperators

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration

set_option maxHeartbeats 1000000

private theorem reweight_normalized {w v f : ℕ → ℝ} {ε M N : ℝ}
    (sw : HasSum w M) (sv : HasSum v N) (wnonneg : ∀ i, 0 ≤ w i)
    (wpos : 0 < M) (εNonneg : 0 ≤ ε) (hε : ε < 1)
    (lo : ∀ i, (1-ε)*w i ≤ v i) (hi : ∀ i, v i ≤ w i)
    (unit : ∀ i, |f i| ≤ 1) :
    |(∑' i, v i*f i)/N - (∑' i, w i*f i)/M| ≤ ε/(1-ε) := by
  have hpos : 0 < 1-ε := sub_pos.mpr hε
  have Nlo : (1-ε)*M ≤ N := by
    rw [← (sw.mul_left (1-ε)).tsum_eq, ← sv.tsum_eq]
    exact (sw.mul_left _).summable.tsum_le_tsum lo sv.summable
  have Nhi : N ≤ M := by
    rw [← sv.tsum_eq, ← sw.tsum_eq]
    exact sv.summable.tsum_le_tsum hi sw.summable
  have Npos := (mul_pos hpos wpos).trans_le Nlo
  have vnonneg (i : ℕ) : 0 ≤ v i := (mul_nonneg hpos.le (wnonneg i)).trans (lo i)
  have baseLe (i : ℕ) : 0 ≤ w i / M := div_nonneg (wnonneg i) wpos.le
  have εle : ε ≤ ε/(1-ε) := (le_div_iff₀ hpos).2 (by nlinarith only [mul_nonneg εNonneg εNonneg])
  have per (i : ℕ) : |v i/N-w i/M| ≤ (ε/(1-ε))*(w i/M) := by
    have low : (1-ε)*(w i/M) ≤ v i/N := calc
      _ = ((1-ε)*w i)/M := by ring
      _ ≤ ((1-ε)*w i)/N :=
        div_le_div_of_nonneg_left (mul_nonneg hpos.le (wnonneg i)) Npos Nhi
      _ ≤ _ := div_le_div_of_nonneg_right (lo i) Npos.le
    have high : v i/N ≤ (1/(1-ε))*(w i/M) := calc
      _ ≤ w i/N := div_le_div_of_nonneg_right (hi i) Npos.le
      _ ≤ w i/((1-ε)*M) :=
        div_le_div_of_nonneg_left (wnonneg i) (mul_pos hpos wpos) Nlo
      _ = _ := by field_simp
    have hiCoeff : 1/(1-ε) = 1+ε/(1-ε) := by
      field_simp
      ring
    rw [hiCoeff, add_mul] at high
    apply abs_le.mpr
    exact ⟨by
      have h := mul_le_mul_of_nonneg_right εle (baseLe i)
      linarith only [low, h],
      by linarith only [high]⟩
  have absSr : HasSum (fun i => (ε/(1-ε))*(w i/M)) (ε/(1-ε)) := by
    simpa only [div_self wpos.ne', mul_one] using (sw.div_const M).mul_left (ε/(1-ε))
  have svf : Summable (fun i => (v i*f i)/N) := ((sv.summable.of_norm_bounded (f := fun i => v i*f i) (fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (vnonneg i)]
    exact mul_le_of_le_one_right (vnonneg i) (unit i))).div_const _)
  have swf : Summable (fun i => (w i*f i)/M) := ((sw.summable.of_norm_bounded (f := fun i => w i*f i) (fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wnonneg i)]
    exact mul_le_of_le_one_right (wnonneg i) (unit i))).div_const _)
  have hdom (i : ℕ) :
      |(v i*f i)/N-(w i*f i)/M| ≤ (ε/(1-ε))*(w i/M) := by
    rw [show (v i*f i)/N-(w i*f i)/M = (v i/N-w i/M)*f i by ring, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (unit i)).trans (per i)
  rw [← tsum_div_const (f := fun i => v i*f i) (a := N),
    ← tsum_div_const (f := fun i => w i*f i) (a := M),
    ← svf.tsum_sub swf, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded absSr (fun i => by simpa only [Real.norm_eq_abs] using hdom i)

private theorem actual_width_one_base_error (t : ℝ) :
    |actualTrace 1 t / actualTrace 1 0 - K t / K 0| ≤ 3/785 := by
  let w := baseWeight actualFrequency
  let v := actualWeight 1
  let f := fun i => Real.cos (actualFrequency i*t)
  have hBase (s : ℝ) :
      HasSum (fun i => w i * Real.cos (actualFrequency i*s)) (K s) :=
    Complex.hasSum_ofReal.mp
      (ActualKernelGlobalStrictPositivity.actual_cosine_hasSum _root_.riemannHypothesis s)
  have h0 : HasSum w (K 0) := by simpa using hBase 0
  have hw : ∀ i, 0 ≤ w i := by intro i; unfold w baseWeight; positivity
  have bound (i : ℕ) : (196 : ℝ) < actualFrequency i ^ 2 := by
    have h := actual_height_gt_fourteen (actualZero i)
      (actualData.zero_isNontrivial (actualOccurrenceEquiv i).1)
    change 14 < |actualFrequency i| at h
    nlinarith only [sq_abs (actualFrequency i),
      mul_pos (by linarith : 0 < |actualFrequency i|-14)
        (by positivity : 0 < |actualFrequency i|+14)]
  have lo (i : ℕ) : (1-3/788)*w i ≤ v i := by
    unfold w v baseWeight actualWeight
    norm_num only [one_pow]
    have h₁ : 0 < (1/4:ℝ)+actualFrequency i^2 := by positivity
    have h₂ : 0 < (1:ℝ)+actualFrequency i^2 := by positivity
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ h₁ h₂]
    linarith [bound i]
  have hi (i : ℕ) : v i ≤ w i := by
    unfold w v baseWeight actualWeight
    exact one_div_le_one_div_of_le (by positivity) (by norm_num)
  have est := reweight_normalized h0 ((actualWeight_summable zero_lt_one).hasSum) hw K_zero_pos
    (by norm_num : (0:ℝ) ≤ 3/788) (by norm_num : (3/788:ℝ) < 1)
    lo hi (fun i => Real.abs_cos_le_one (actualFrequency i*t))
  have v0 : actualTrace 1 0 = ∑' i, v i := by
    simp [actualTrace, v, actualWeight, actualFrequency]
  have vt : actualTrace 1 t = ∑' i, v i*f i := rfl
  rw [v0, vt, ← (hBase t).tsum_eq]
  convert est using 1
  norm_num

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration
namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration

open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth

noncomputable def clockVisibility (t : ℝ) := actualTrace 1 t / actualTrace 1 0

theorem actual_calibration_intervals :
    let t := Real.log 2 / 3
    let x := clockVisibility t
    let y := clockVisibility (2*t)
    let z := clockVisibility (3*t)
    (-0.144 < x ∧ x < -0.131) ∧ (0.135 < y ∧ y < 0.147) ∧
      (-0.381 < z ∧ z < -0.368) ∧ 0.225 < |z-x| ∧ 0.458 < |x+z-2*x*y| := by
  let t := Real.log 2/3
  let x := clockVisibility t
  let y := clockVisibility (2*t)
  let z := clockVisibility (3*t)
  change (-0.144 < x ∧ x < -0.131) ∧ (0.135 < y ∧ y < 0.147) ∧
    (-0.381 < z ∧ z < -0.368) ∧ 0.225 < |z-x| ∧ 0.458 < |x+z-2*x*y|
  obtain ⟨hx₀,hy₀,hz₀⟩ := actual_base_three_intervals
  have hx := abs_le.mp (actual_width_one_base_error t)
  have hy := abs_le.mp (actual_width_one_base_error (2*t))
  have hz := abs_le.mp (actual_width_one_base_error (3*t))
  change -(3/785 : ℝ) ≤ x - K t / K 0 ∧ x - K t / K 0 ≤ 3/785 at hx
  change -(3/785 : ℝ) ≤ y - K (2*t) / K 0 ∧ y - K (2*t) / K 0 ≤ 3/785 at hy
  change -(3/785 : ℝ) ≤ z - K (3*t) / K 0 ∧ z - K (3*t) / K 0 ≤ 3/785 at hz
  have hx₁ : (-0.142 : ℝ) < x ∧ x < -0.134 :=
    ⟨by linarith only [hx.1,hx₀.1], by linarith only [hx.2,hx₀.2]⟩
  have hy₁ : (0.137 : ℝ) < y ∧ y < 0.146 :=
    ⟨by linarith only [hy.1,hy₀.1], by linarith only [hy.2,hy₀.2]⟩
  have hz₁ : (-0.380 : ℝ) < z ∧ z < -0.371 :=
    ⟨by linarith only [hz.1,hz₀.1], by linarith only [hz.2,hz₀.2]⟩
  have diff : z-x < -0.225 := by linarith only [hz₁.2,hx₁.1]
  have product : (-x)*y ≤ (0.142 : ℝ)*0.146 := by
    exact mul_le_mul (by linarith only [hx₁.1]) hy₁.2.le
      (by linarith only [hy₁.1]) (by norm_num)
  have sum : x+z-2*x*y < -0.458 := by linarith only [hx₁.2,hz₁.2,product]
  refine ⟨⟨by linarith only [hx₁.1], by linarith only [hx₁.2]⟩,
    ⟨by linarith only [hy₁.1], by linarith only [hy₁.2]⟩,
    ⟨by linarith only [hz₁.1], by linarith only [hz₁.2]⟩, ?_, ?_⟩
  · rw [abs_of_neg (by linarith only [diff])]
    linarith only [diff]
  · rw [abs_of_neg (by linarith only [sum])]
    linarith only [sum]

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration

open MeasureTheory Complex
open scoped ENNReal
open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace
open ActualPoissonWidth ActualPoissonClockPeriods

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration

private noncomputable def signedAtom (w frequency : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (w/2)) • (Measure.dirac frequency + Measure.dirac (-frequency))

private theorem signedAtom_mass (w frequency : ℝ) :
    signedAtom w frequency Set.univ = ENNReal.ofReal w := by
  simp only [signedAtom, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul]
  rw [show (1+1 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, mul_comm,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

private theorem signedAtom_char (w frequency t : ℝ) (hw : 0 ≤ w) :
    charFun (signedAtom w frequency) t = (↑(w * Real.cos (frequency*t)) : ℂ) := by
  unfold signedAtom
  rw [charFun_apply_real, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by positivity : 0 ≤ w/2)]
  rw [show (↑t : ℂ) * ↑frequency = ↑(frequency*t) by push_cast; ring,
    show (↑t : ℂ) * ↑(-frequency) = -↑(frequency*t) by push_cast; ring,
    ← Complex.two_cos, ← Complex.ofReal_cos]
  simp [Complex.real_smul]
  ring

noncomputable def actualSignedLaw : Measure ℝ :=
  Measure.sum (fun i => signedAtom
    (actualWeight 1 i / (∑' j, actualWeight 1 j)) (actualFrequency i))

private theorem actual_mass_pos : 0 < ∑' j, actualWeight 1 j :=
  (actualWeight_pos zero_lt_one 0).trans_le
    ((actualWeight_summable zero_lt_one).le_tsum 0 (fun i _ => (actualWeight_pos zero_lt_one i).le))

instance : IsProbabilityMeasure actualSignedLaw := by
  apply isProbabilityMeasure_iff.mpr
  unfold actualSignedLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [signedAtom_mass]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i => div_nonneg (actualWeight_pos zero_lt_one i).le actual_mass_pos.le)
    ((actualWeight_summable zero_lt_one).div_const _), tsum_div_const,
    div_self actual_mass_pos.ne', ENNReal.ofReal_one]

theorem actual_signed_char (t : ℝ) :
    charFun actualSignedLaw t = ↑(actualTrace 1 t / actualTrace 1 0) := by
  let X := fun x : ℝ => exp ((t : ℂ) * x * I)
  have X_integrable : Integrable X actualSignedLaw := by
    apply Integrable.of_bound (f := X) (by dsimp [X]; fun_prop) 1
    filter_upwards with x
    simp [X, Complex.norm_exp]
  rw [charFun_apply_real]
  change (∫ x, X x ∂actualSignedLaw) = _
  unfold actualSignedLaw
  rw [integral_sum_measure X_integrable, actualTrace_normalized_eq_spectral, Complex.ofReal_tsum]
  refine tsum_congr (fun i => ?_)
  rw [← charFun_apply_real]
  exact signedAtom_char _ _ _ (div_nonneg (actualWeight_pos zero_lt_one i).le actual_mass_pos.le)

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration

open D5.S3.Weil.Mertens.IntegratedExplicit
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Zeros.CompletedZeta (xiReading)
open PoissonTrace.ActualPoissonWidth PoissonTrace.ActualPoissonClockPeriods

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration

theorem actual_trace_mass_logDeriv :
    actualTrace 1 0 = (logDeriv xiReading (3/2 : ℂ)).re := by
  have hh : (1 : ℝ) < (3/2 : ℂ).re := by norm_num [Complex.div_re]
  have res := Complex.hasSum_re (actual_normalized_resolvent hh)
  have base := Complex.hasSum_ofReal.mp
    (ActualKernelGlobalStrictPositivity.actual_cosine_hasSum _root_.riemannHypothesis 0)
  simp only [mul_zero, Real.cos_zero, mul_one, ActualKernelLocalPositivity.K_zero] at base
  have adjust := res.sub (base.mul_left (1/2))
  have sum_eq : (fun i : ℕ =>
      (1 / ((3/2 : ℂ) - actualZero i) + 1 / actualZero i).re -
        (1/2) * (1 / (1/4 + (actualZero i).im ^ 2))) = actualWeight 1 := by
    funext i
    have line := RHSharpActualEnvelope.on_line _root_.riemannHypothesis i
    simp only [actualWeight, actualFrequency, Complex.add_re, one_div, Complex.inv_re,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, line, one_pow]
    norm_num [Complex.div_re, Complex.div_im]
    ring
  rw [sum_eq] at adjust
  have htrace : actualTrace 1 0 = ∑' i, actualWeight 1 i := by
    simp only [actualTrace, actualWeight, actualFrequency, mul_zero, Real.cos_zero, mul_one]
  rw [htrace, adjust.tsum_eq, Complex.add_re]
  simp
  ring

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration
