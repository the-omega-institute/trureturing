/- GID: D5/S3/Weil/ZetaTail/DyadicLogMoment
   generality: G
   mirror-B: D5/B/S3/Weil/ZetaTail/DyadicLogMoment
   mirror-E: none(waiver:analytic-inequality)
   anchors: [mathlib/module/Mathlib.Analysis.SumIntegralComparisons]
   utility: none
   digest: Dyadic band growth determines the logarithmic tail and its divergence threshold. -/

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Logarithmic moments from dyadic band counts

The proof uses a disjoint half-open partition of the strict tail and comparison
with an affine real-power series.
-/

namespace D5.S3.Weil.ZetaTail.DyadicLogMoment

set_option autoImplicit false

noncomputable section

open Set

private theorem logMomentKernel_bounds {s x t : ℝ}
    (hs : 0 ≤ s) (hx : 2 ≤ x) (ht : t ∈ Ioc x (2 * x)) :
    1 / (2 ^ (s + 1) * (x * Real.log x ^ s)) ≤ 1 / (t * Real.log t ^ s) ∧
      1 / (t * Real.log t ^ s) ≤ 1 / (x * Real.log x ^ s) := by
  have hxpos : 0 < x := by linarith
  have htpos : 0 < t := hxpos.trans ht.1
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  have hloglo : Real.log x ≤ Real.log t := Real.log_le_log hxpos ht.1.le
  have hlog₂ : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hloghi : Real.log t ≤ 2 * Real.log x := by
    calc
      Real.log t ≤ Real.log (2 * x) := Real.log_le_log htpos ht.2
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hxpos.ne'
      _ ≤ 2 * Real.log x := by linarith
  have hpowlo := Real.rpow_le_rpow hlogx.le hloglo hs
  have hpowhi := Real.rpow_le_rpow hlogt.le hloghi hs
  have hdx : 0 < x * Real.log x ^ s := mul_pos hxpos (Real.rpow_pos_of_pos hlogx _)
  have hdt : 0 < t * Real.log t ^ s := mul_pos htpos (Real.rpow_pos_of_pos hlogt _)
  have hlo : t * Real.log t ^ s ≤ 2 ^ (s + 1) * (x * Real.log x ^ s) := by
    calc
      t * Real.log t ^ s ≤ (2 * x) * (2 * Real.log x) ^ s :=
        mul_le_mul ht.2 hpowhi (Real.rpow_nonneg hlogt.le _) (by positivity)
      _ = 2 ^ (s + 1) * (x * Real.log x ^ s) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hlogx.le,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring
  have hhi : x * Real.log x ^ s ≤ t * Real.log t ^ s :=
    mul_le_mul ht.1.le hpowlo (Real.rpow_nonneg hlogx.le _) htpos.le
  exact ⟨one_div_le_one_div_of_le hdt hlo, one_div_le_one_div_of_le hdx hhi⟩

open MeasureTheory
open scoped ENNReal

private theorem logMomentShell_bounds (ν : Measure ℝ) {s x c C : ℝ}
    (hs : 0 ≤ s) (hx : 2 ≤ x)
    (hlo : ENNReal.ofReal (c * (x * Real.log x)) ≤ ν (Ioc x (2 * x)))
    (hhi : ν (Ioc x (2 * x)) ≤ ENNReal.ofReal (C * (x * Real.log x))) :
    ENNReal.ofReal ((c / 2 ^ (s + 1)) * Real.log x ^ (1 - s)) ≤
        (∫⁻ t in Ioc x (2 * x), ENNReal.ofReal (1 / (t * Real.log t ^ s)) ∂ν) ∧
      (∫⁻ t in Ioc x (2 * x), ENNReal.ofReal (1 / (t * Real.log t ^ s)) ∂ν) ≤
        ENNReal.ofReal (C * Real.log x ^ (1 - s)) := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogpow := Real.rpow_pos_of_pos hlogx s
  have h₂pow : 0 < (2 : ℝ) ^ (s + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hloIdentity :
      1 / (2 ^ (s + 1) * (x * Real.log x ^ s)) * (c * (x * Real.log x)) =
        (c / 2 ^ (s + 1)) * Real.log x ^ (1 - s) := by
    rw [Real.rpow_sub hlogx, Real.rpow_one]
    field_simp
  have hhiIdentity :
      1 / (x * Real.log x ^ s) * (C * (x * Real.log x)) =
        C * Real.log x ^ (1 - s) := by
    rw [Real.rpow_sub hlogx, Real.rpow_one]
    field_simp
  constructor
  · rw [← hloIdentity, ENNReal.ofReal_mul (by positivity)]
    calc
      _ ≤ ENNReal.ofReal (1 / (2 ^ (s + 1) * (x * Real.log x ^ s))) * ν (Ioc x (2 * x)) :=
        by gcongr
      _ ≤ _ := by
        rw [← setLIntegral_const]
        apply setLIntegral_mono' measurableSet_Ioc
        intro t ht
        exact ENNReal.ofReal_le_ofReal (logMomentKernel_bounds hs hx ht).1
  · rw [← hhiIdentity, ENNReal.ofReal_mul (by positivity)]
    calc
      _ ≤ ENNReal.ofReal (1 / (x * Real.log x ^ s)) * ν (Ioc x (2 * x)) := by
        rw [← setLIntegral_const]
        apply setLIntegral_mono' measurableSet_Ioc
        intro t ht
        exact ENNReal.ofReal_le_ofReal (logMomentKernel_bounds hs hx ht).2
      _ ≤ _ := by gcongr

private theorem logMomentTail_sum (ν : Measure ℝ) {G : ℝ} (hG : 0 < G)
    (k : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioi G, k u ∂ν) =
      ∑' j : ℕ, ∫⁻ u in Ioc (G * 2 ^ j) (2 * (G * 2 ^ j)), k u ∂ν := by
  let f : ℕ → ℝ := fun j => G * 2 ^ j
  have hstep (j : ℕ) : f (Order.succ j) = 2 * f j := by
    change G * 2 ^ (j + 1) = 2 * (G * 2 ^ j)
    rw [pow_succ]
    ring
  have hmono : Monotone f := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hG.le
  have hcover : (⋃ j : ℕ, Ioc (f j) (f (Order.succ j))) = Ioi G := by
    have hbottom : f (⊥ : ℕ) = G := by simp [f]
    rw [← hbottom]
    apply iUnion_Ioc_map_succ_eq_Ioi (fun j => hmono bot_le)
    rintro ⟨U, hU⟩
    obtain ⟨j, hj⟩ := exists_nat_gt (U / G)
    have hjpow : (j : ℝ) < 2 ^ j := by exact_mod_cast j.lt_two_pow_self
    have hj' := hj.trans hjpow
    have hle := hU (mem_range_self j)
    have hlt : U < f j := by
      have hlt' := (div_lt_iff₀ hG).mp hj'
      simpa [f, mul_comm G] using hlt'
    exact (not_lt_of_ge hle) hlt
  rw [← hcover, lintegral_iUnion (fun _ => measurableSet_Ioc) hmono.pairwise_disjoint_on_Ioc_succ]
  simp only [hstep, f]

private theorem logMomentTail_compare (ν : Measure ℝ) {s G c C : ℝ}
    (hs : 0 ≤ s) (hG : 2 ≤ G)
    (hcount : ∀ j : ℕ,
      let x := G * 2 ^ j
      ENNReal.ofReal (c * (x * Real.log x)) ≤ ν (Ioc x (2 * x)) ∧
      ν (Ioc x (2 * x)) ≤ ENNReal.ofReal (C * (x * Real.log x))) :
    (∑' j : ℕ, ENNReal.ofReal ((c / 2 ^ (s + 1)) *
      (Real.log G + j * Real.log 2) ^ (1 - s))) ≤
        (∫⁻ t in Ioi G, ENNReal.ofReal (1 / (t * Real.log t ^ s)) ∂ν) ∧
      (∫⁻ t in Ioi G, ENNReal.ofReal (1 / (t * Real.log t ^ s)) ∂ν) ≤
        (∑' j : ℕ, ENNReal.ofReal (C * (Real.log G + j * Real.log 2) ^ (1 - s))) := by
  have hGpos : 0 < G := by linarith
  rw [logMomentTail_sum ν hGpos]
  have hband (j : ℕ) := by
    have hx : G ≤ G * 2 ^ j := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hGpos.le
    have hlog : Real.log (G * 2 ^ j) = Real.log G + j * Real.log 2 := by
      rw [Real.log_mul hGpos.ne' (pow_ne_zero _ (by norm_num)), Real.log_pow]
    have h := logMomentShell_bounds ν hs (hG.trans hx)
      (hcount j).1 (hcount j).2
    rwa [hlog] at h
  exact ⟨ENNReal.tsum_le_tsum fun j => (hband j).1,
    ENNReal.tsum_le_tsum fun j => (hband j).2⟩

open Filter Topology

private theorem affinePowerIntegral {A d p : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hp : p < -1) :
    IntegrableOn (fun t : ℝ => (A + d * t) ^ p) (Ioi 0) ∧
      (∫ t in Ioi 0, (A + d * t) ^ p) = A ^ (p + 1) / ((-p - 1) * d) := by
  let primitive := fun t : ℝ => (A + d * t) ^ (p + 1) / ((p + 1) * d)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt primitive ((A + d * t) ^ p) t := by
    intro t ht
    have hbase : 0 < A + d * t := by linarith [mul_nonneg hd.le (mem_Ici.mp ht)]
    have hlinear : HasDerivAt (fun x => A + d * x) d t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul d).const_add A
    have h := (hlinear.rpow_const (p := p + 1) (Or.inl hbase.ne')).div_const ((p + 1) * d)
    rw [show p + 1 - 1 = p by ring] at h
    convert h using 1
    field_simp [show p + 1 ≠ 0 by linarith, hd.ne']
  have hbaseLim : Tendsto (fun t : ℝ => A + d * t) atTop atTop :=
    tendsto_atTop_add_const_left _ A (tendsto_id.const_mul_atTop hd)
  have hLim : Tendsto primitive atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < -(p + 1) by linarith)).comp hbaseLim).div_const
      ((p + 1) * d)
    simpa only [neg_neg, zero_div, primitive, Function.comp_apply] using h
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun t ht => Real.rpow_nonneg (by linarith [mul_nonneg hd.le (mem_Ioi.mp ht).le]) _) hLim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hLim]
  simp only [primitive, mul_zero, add_zero, zero_sub]
  rw [← neg_div, show (-p - 1) * d = -((p + 1) * d) by ring, div_neg, neg_div]

private theorem affinePowerSeriesBounds {A d p : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hp : p < -1) :
    Summable (fun j : ℕ => (A + d * j) ^ p) ∧
    A ^ (p + 1) / ((-p - 1) * d) ≤ ∑' j : ℕ, (A + d * j) ^ p ∧
    (∑' j : ℕ, (A + d * j) ^ p) ≤ A ^ p + A ^ (p + 1) / ((-p - 1) * d) := by
  let f : ℝ → ℝ := fun t => (A + d * t) ^ p
  have ha : AntitoneOn f (Ici 0) := by
    intro x hx y _ hxy
    change (A + d * y) ^ p ≤ (A + d * x) ^ p
    exact Real.rpow_le_rpow_of_nonpos
      (by linarith [mul_nonneg hd.le (mem_Ici.mp hx)])
      (by linarith [mul_le_mul_of_nonneg_left hxy hd.le])
      (by linarith)
  have hn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := by
    intro t ht
    exact Real.rpow_nonneg (by linarith [mul_nonneg hd.le (mem_Ioi.mp ht).le]) _
  obtain ⟨hint, hvalue⟩ := affinePowerIntegral hA hd hp
  have hsum := ha.summable_of_integrableOn_Ioi_zero hint hn
  have hlow := ha.integral_le_tsum hsum hn
  have hhigh := ha.tsum_le_integral hint hn
  change (∫ x in Ioi 0, (A + d * x) ^ p) ≤ _ at hlow
  change _ ≤ (A + d * 0) ^ p + ∫ x in Ioi 0, (A + d * x) ^ p at hhigh
  rw [hvalue] at hlow hhigh
  simpa only [mul_zero, add_zero] using And.intro hsum (And.intro hlow hhigh)

private theorem logMomentTail_finite_bounds (ν : Measure ℝ) {s G c C : ℝ}
    (hs : 2 < s) (hG : 2 ≤ G) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hcount : ∀ j : ℕ,
      let x := G * 2 ^ j
      ENNReal.ofReal (c * (x * Real.log x)) ≤ ν (Ioc x (2 * x)) ∧
      ν (Ioc x (2 * x)) ≤ ENNReal.ofReal (C * (x * Real.log x))) :
    let integralBound := Real.log G ^ (2 - s) / ((s - 2) * Real.log 2)
    let tail := ∫⁻ t in Ioi G, ENNReal.ofReal (1 / (t * Real.log t ^ s)) ∂ν
    ENNReal.ofReal ((c / 2 ^ (s + 1)) * integralBound) ≤ tail ∧
    tail ≤ ENNReal.ofReal (C * (Real.log G ^ (1 - s) + integralBound)) := by
  dsimp only
  have ha : 0 < Real.log G := Real.log_pos (by linarith)
  have hb : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let f : ℕ → ℝ := fun j => (Real.log G + j * Real.log 2) ^ (1 - s)
  have hnonneg (j : ℕ) : 0 ≤ f j := by
    exact Real.rpow_nonneg (by positivity : 0 ≤ Real.log G + j * Real.log 2) _
  have hseries := affinePowerSeriesBounds ha hb (p := 1 - s) (by linarith)
  have hsummable : Summable f := by simpa only [f, mul_comm _ (Real.log 2)] using hseries.1
  have hcompare := logMomentTail_compare ν (show 0 ≤ s by linarith) hG hcount
  have halg₁ : 1 - s + 1 = 2 - s := by ring
  have halg₂ : -(1 - s) - 1 = s - 2 := by ring
  have hseriesLow : Real.log G ^ (2 - s) / ((s - 2) * Real.log 2) ≤ ∑' j, f j := by
    simpa only [f, halg₁, halg₂, mul_comm _ (Real.log 2)] using hseries.2.1
  have hseriesHigh : (∑' j, f j) ≤
      Real.log G ^ (1 - s) + Real.log G ^ (2 - s) / ((s - 2) * Real.log 2) := by
    simpa only [f, halg₁, halg₂, mul_comm _ (Real.log 2)] using hseries.2.2
  have hk : 0 ≤ c / (2 : ℝ) ^ (s + 1) := by positivity
  have heq (K : ℝ) (hK : 0 ≤ K) :
      ENNReal.ofReal (K * ∑' j, f j) = ∑' j, ENNReal.ofReal (K * f j) := by
    rw [← tsum_mul_left]
    exact ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hK (hnonneg j))
      (hsummable.mul_left K)
  constructor
  · refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hseriesLow hk)).trans ?_
    simpa only [heq _ hk, f] using hcompare.1
  · refine hcompare.2.trans ?_
    rw [← show ENNReal.ofReal (C * ∑' j, f j) =
        ∑' j : ℕ, ENNReal.ofReal (C * (Real.log G + j * Real.log 2) ^ (1 - s)) from heq C hC]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hseriesHigh hC)

private theorem affinePowerSeries_infinite_of_one_le {A d k p : ℝ} (hA : 1 ≤ A) (hd : 0 < d)
    (hk : 0 < k) (hp : -1 ≤ p) :
    (∑' j : ℕ, ENNReal.ofReal (k * (A + j * d) ^ p)) = ∞ := by
  let f : ℕ → ℝ := fun j => k * (A + j * d) ^ p
  have hf (j : ℕ) : 0 ≤ f j := by
    dsimp only [f]
    positivity
  have hcomp (j : ℕ) : (k / (A + d)) * (1 / ((j : ℝ) + 1)) ≤ f j := by
    have hbase : 1 ≤ A + j * d := by linarith [mul_nonneg (Nat.cast_nonneg j) hd.le]
    have hbasepos : 0 < A + j * d := zero_lt_one.trans_le hbase
    have hden : A + j * d ≤ (A + d) * ((j : ℝ) + 1) := by
      nlinarith [mul_nonneg (show 0 ≤ A by linarith) (Nat.cast_nonneg j)]
    calc
      _ = k * (1 / ((A + d) * ((j : ℝ) + 1))) := by simp only [div_eq_mul_inv, one_mul, mul_inv_rev]; ring
      _ ≤ k * (1 / (A + j * d)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hbasepos hden) hk.le
      _ ≤ f j := by
        rw [← inv_eq_one_div, ← Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hp) hk.le
  have hc : 0 < k / (A + d) := by positivity
  by_contra h
  change (∑' j, ENNReal.ofReal (f j)) ≠ ∞ at h
  have hsum : Summable f := by
    simp only [ENNReal.ofReal, ENNReal.tsum_coe_ne_top_iff_summable_coe,
      Real.coe_toNNReal _ (hf _)] at h
    exact h
  have hh := Summable.of_nonneg_of_le
    (fun j : ℕ => show 0 ≤ (k / (A + d)) * (1 / ((j : ℝ) + 1)) by positivity) hcomp hsum
  have hharmonic : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1)) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hh.mul_left (k / (A + d))⁻¹
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).1
  simpa only [Nat.cast_add, Nat.cast_one] using hharmonic

private theorem affinePowerSeries_infinite {A d k p : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hk : 0 < k) (hp : -1 ≤ p) :
    (∑' j : ℕ, ENNReal.ofReal (k * (A + j * d) ^ p)) = ∞ := by
  let f : ℕ → ℝ := fun j => k * (A + j * d) ^ p
  have hf (j : ℕ) : 0 ≤ f j := by
    dsimp only [f]
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / d)
  have hshift : 1 ≤ A + N * d := by
    have h := (div_lt_iff₀ hd).mp hN
    linarith
  by_contra h
  change (∑' j, ENNReal.ofReal (f j)) ≠ ∞ at h
  have hsum : Summable f := by
    simp only [ENNReal.ofReal, ENNReal.tsum_coe_ne_top_iff_summable_coe,
      Real.coe_toNNReal _ (hf _)] at h
    exact h
  have htail : Summable (fun j : ℕ => k * ((A + N * d) + j * d) ^ p) := by
    have hs := (summable_nat_add_iff N).2 hsum
    convert hs using 1
    ext j
    simp only [f, Nat.cast_add]
    ring_nf
  have heq := ENNReal.ofReal_tsum_of_nonneg
    (fun j : ℕ => show 0 ≤ k * ((A + N * d) + j * d) ^ p by positivity) htail
  rw [affinePowerSeries_infinite_of_one_le hshift hd hk hp] at heq
  exact ENNReal.ofReal_ne_top heq

/-- Two-sided dyadic band growth gives a logarithmic moment tail with threshold two. -/
theorem logMomentTail_of_dyadic_count (ν : Measure ℝ) {s G c C : ℝ}
    (hs : 0 ≤ s) (hG : 2 ≤ G) (hc : 0 < c)
    (hcount : ∀ j : ℕ,
      let x := G * 2 ^ j
      ENNReal.ofReal (c * (x * Real.log x)) ≤ ν (Ioc x (2 * x)) ∧
      ν (Ioc x (2 * x)) ≤ ENNReal.ofReal (C * (x * Real.log x))) :
    let tail := ∫⁻ t in Ioi G, ENNReal.ofReal (1 / (t * Real.log t ^ s)) ∂ν
    (2 < s →
      let integralBound := Real.log G ^ (2 - s) / ((s - 2) * Real.log 2)
      ENNReal.ofReal ((c / 2 ^ (s + 1)) * integralBound) ≤ tail ∧
      tail ≤ ENNReal.ofReal (C * (Real.log G ^ (1 - s) + integralBound))) ∧
    (s ≤ 2 → tail = ∞) := by
  dsimp only
  have hC : 0 ≤ C := by
    have hGlog : 0 < G * Real.log G := mul_pos (by linarith) (Real.log_pos (by linarith))
    by_contra! hn
    have hband := hcount 0
    simp only [pow_zero, mul_one] at hband
    have h := hband.1.trans hband.2
    rw [ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg hn.le hGlog.le)] at h
    exact (ENNReal.ofReal_pos.2 (mul_pos hc hGlog)).not_ge h
  refine ⟨fun hs' => logMomentTail_finite_bounds ν hs' hG hc.le hC hcount, ?_⟩
  intro hs'
  have hlogG : 0 < Real.log G := Real.log_pos (by linarith)
  have hk : 0 < c / (2 : ℝ) ^ (s + 1) :=
    div_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  have ht := affinePowerSeries_infinite hlogG (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hk
    (show -1 ≤ 1 - s by linarith)
  have hcompare := (logMomentTail_compare ν hs hG hcount).1
  rw [ht] at hcompare
  exact top_le_iff.1 hcompare

end

end D5.S3.Weil.ZetaTail.DyadicLogMoment
