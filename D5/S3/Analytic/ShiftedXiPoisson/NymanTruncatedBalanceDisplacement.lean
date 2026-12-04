/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanTruncatedBalanceDisplacement
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanTruncatedBalanceDisplacement
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: Compare the three-node threshold with the root of its truncated balance. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The first two integral terms give a locally increasing truncated balance.
Its root displacement is controlled by the second resolvent remainder. -/

set_option autoImplicit false

open Filter Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement

open NymanThreeEndpointThresholdScale (clusterDepth scaledPole)
open NymanMovingDepthResolventCorrection (smoothFactor firstFactor)

def gapNormalizer (p q : ℝ) : ℝ := p * q * (p + q)

def gapScale (k : ℕ) (p q : ℝ) : ℝ :=
  gapNormalizer p q ^ (((k + 2 : ℕ) : ℝ)⁻¹)

def limitScale (k : ℕ) : ℝ :=
  (2 * ((k : ℝ) + 1)) ^ (((k + 2 : ℕ) : ℝ)⁻¹)

private def depthPower (m : ℕ) (x : ℝ) : ℝ := ((1 - x)⁻¹) ^ m

private def truncatedIntegral (m : ℕ) (r x : ℝ) : ℝ :=
  2 * depthPower m x - 2 * r * (2 * depthPower m x + (m : ℝ) * depthPower (m + 1) x)

/-- Multiply the two retained integral terms by the rescaled pole power. -/
def truncatedBalance (k : ℕ) (p q l y : ℝ) : ℝ :=
  y ^ (k + 2) * truncatedIntegral (k + 1) (p * q) (l * y) - scaledPole p q k (1, l * y)

private def truncatedIntegralSlope (m : ℕ) (r x : ℝ) : ℝ :=
  2 * (m : ℝ) * depthPower (m + 1) x -
    2 * r * (2 * (m : ℝ) * depthPower (m + 1) x +
      (m : ℝ) * ((m : ℝ) + 1) * depthPower (m + 2) x)

private def poleSlope (p q : ℝ) : ℝ :=
  (clusterDepth p 1)⁻¹ * (clusterDepth q 1)⁻¹ *
    (2 + 4 * (clusterDepth p 1)⁻¹ + 4 * (clusterDepth q 1)⁻¹)

private def balanceSlope (k : ℕ) (p q l y : ℝ) : ℝ :=
  ((k : ℝ) + 2) * y ^ (k + 1) * truncatedIntegral (k + 1) (p * q) (l * y) +
    y ^ (k + 2) * (l * truncatedIntegralSlope (k + 1) (p * q) (l * y)) -
    l * poleSlope p q

private theorem depthPower_hasDerivAt (m : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (depthPower m) ((m : ℝ) * depthPower (m + 1) x) x := by
  have hx' : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).inv hx'
  cases m with
  | zero =>
      have hzero : depthPower 0 = fun _ : ℝ => 1 := funext fun _ => pow_zero _
      rw [hzero]
      simpa using hasDerivAt_const x (1 : ℝ)
  | succ n =>
      convert h.pow (n + 1) using 1
      · rfl
      · simp [depthPower, pow_succ]
        ring

private theorem truncatedIntegral_hasDerivAt (m : ℕ) (r : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (truncatedIntegral m r) (truncatedIntegralSlope m r x) x := by
  have hm := depthPower_hasDerivAt m hx
  have hm' := depthPower_hasDerivAt (m + 1) hx
  convert (hm.const_mul 2).sub (((hm.const_mul 2).add
    (hm'.const_mul (m : ℝ))).const_mul (2 * r)) using 1
  · rfl
  · simp only [truncatedIntegralSlope, Nat.cast_add, Nat.cast_one]
    ring

private theorem truncatedBalance_hasDerivAt (k : ℕ) (p q l y : ℝ) (hy : l * y < 1) :
    HasDerivAt (truncatedBalance k p q l) (balanceSlope k p q l y) y := by
  have hlin := (hasDerivAt_id y).const_mul l
  have hI := (truncatedIntegral_hasDerivAt (k + 1) (p * q) hy).comp y hlin
  have hP : HasDerivAt (fun v : ℝ => scaledPole p q k (1, l * v)) (l * poleSlope p q) y := by
    unfold scaledPole poleSlope
    convert (((hlin.const_mul
      (2 + 4 * (clusterDepth p 1)⁻¹ + 4 * (clusterDepth q 1)⁻¹)).const_add
      (4 * ((k : ℝ) + 1))).const_mul
      ((clusterDepth p 1)⁻¹ * (clusterDepth q 1)⁻¹)) using 1
    · rfl
    · ring
  convert (((hasDerivAt_id y).pow (k + 2)).mul hI).sub hP using 1
  · rfl
  · simp only [balanceSlope, Nat.cast_add, Nat.cast_ofNat, Function.comp_apply, Pi.pow_apply,
      id_eq, show k + 2 - 1 = k + 1 by omega, mul_one]
    ring

private theorem truncatedIntegral_eq (m : ℕ) (p q x : ℝ) :
    truncatedIntegral m (p * q) x =
      2 * smoothFactor m (1 - x) 0 - 2 * p * q * firstFactor m (1 - x) 0 := by
  unfold truncatedIntegral depthPower smoothFactor firstFactor
  change _ = 2 * ((1 + 0 : ℝ)⁻¹ ^ 2 * ((1 - x + 0)⁻¹) ^ m) -
    2 * p * q * (2 * (1 + 0 : ℝ)⁻¹ ^ 3 * ((1 - x + 0)⁻¹) ^ m +
      (m : ℝ) * (1 + 0 : ℝ)⁻¹ ^ 2 * ((1 - x + 0)⁻¹) ^ (m + 1))
  simp only [add_zero, inv_one, one_pow, one_mul, mul_one]
  ring


private theorem gapNormalizer_pos {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    0 < gapNormalizer p q := by
  have hq := hp.trans hpq
  unfold gapNormalizer
  positivity

private theorem gapScale_pos (k : ℕ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    0 < gapScale k p q :=
  Real.rpow_pos_of_pos (gapNormalizer_pos hp hpq) _

private theorem gapScale_pow (k : ℕ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    gapScale k p q ^ (k + 2) = gapNormalizer p q :=
  Real.rpow_inv_natCast_pow (gapNormalizer_pos hp hpq).le (by omega)

private theorem limitScale_pos (k : ℕ) : 0 < limitScale k :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem limitScale_pow (k : ℕ) :
    limitScale k ^ (k + 2) = 2 * ((k : ℝ) + 1) :=
  Real.rpow_inv_natCast_pow (by positivity) (by omega)

private theorem gap_limits (k : ℕ) {p q : ℝ → ℝ}
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) :
    Tendsto p (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun e => gapNormalizer (p e) (q e)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun e => gapScale k (p e) (q e)) (𝓝[>] 0) (𝓝 0) := by
  have hp := squeeze_zero' (hpq.mono fun _ h => h.1.le) (hpq.mono fun _ h => h.2.le) hq
  have hN : Tendsto (fun e => gapNormalizer (p e) (q e)) (𝓝[>] 0) (𝓝 0) := by
    simpa [gapNormalizer] using (hp.mul hq).mul (hp.add hq)
  have hroot := (Real.continuousAt_rpow_const 0 (((k + 2 : ℕ) : ℝ)⁻¹)
    (Or.inr (by positivity))).tendsto.comp hN
  refine ⟨hp, hN, ?_⟩
  have hexp : (((k + 2 : ℕ) : ℝ)⁻¹) ≠ 0 := by positivity
  rw [Real.zero_rpow hexp] at hroot
  exact hroot

private theorem truncatedBalance_tendsto (k : ℕ) {p q l y : ℝ → ℝ} {v : ℝ}
    (hp : Tendsto p (𝓝[>] 0) (𝓝 0)) (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hl : Tendsto l (𝓝[>] 0) (𝓝 0)) (hy : Tendsto y (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun e => truncatedBalance k (p e) (q e) (l e) (y e)) (𝓝[>] 0)
      (𝓝 (2 * v ^ (k + 2) - 4 * ((k : ℝ) + 1))) := by
  let f : ℝ × ℝ × ℝ × ℝ → ℝ :=
    fun a => truncatedBalance k a.1 a.2.1 a.2.2.1 a.2.2.2
  have hf : ContinuousAt f (0, 0, 0, v) := by
    unfold f truncatedBalance truncatedIntegral depthPower scaledPole clusterDepth
    fun_prop (disch := norm_num)
  have hv : f (0, 0, 0, v) = 2 * v ^ (k + 2) - 4 * ((k : ℝ) + 1) := by
    simp [f, truncatedBalance, truncatedIntegral, depthPower, scaledPole, clusterDepth, mul_comm]
  simpa only [Function.comp_def, f, hv] using
    hf.tendsto.comp (hp.prodMk_nhds (hq.prodMk_nhds (hl.prodMk_nhds hy)))

private theorem slope_continuousAt (k : ℕ) (v : ℝ) :
    ContinuousAt (fun a : (ℝ × ℝ × ℝ) × ℝ =>
      balanceSlope k a.1.1 a.1.2.1 a.1.2.2 a.2) ((0, 0, 0), v) := by
  unfold balanceSlope truncatedIntegral truncatedIntegralSlope depthPower poleSlope clusterDepth
  fun_prop (disch := norm_num)

private theorem slope_at_origin (k : ℕ) (v : ℝ) :
    balanceSlope k 0 0 0 v = 2 * ((k : ℝ) + 2) * v ^ (k + 1) := by
  simp [balanceSlope, truncatedIntegral, depthPower]
  ring

private theorem eventually_uniform_balance_slope (k : ℕ) {p q l : ℝ → ℝ}
    (hp : Tendsto p (𝓝[>] 0) (𝓝 0)) (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hl : Tendsto l (𝓝[>] 0) (𝓝 0)) :
    let c := limitScale k
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ y ∈ Icc (c / 2) (3 * c / 2),
      l e * y < 1 ∧ ((k : ℝ) + 2) * (c / 2) ^ (k + 1) <
        balanceSlope k (p e) (q e) (l e) y := by
  let c := limitScale k
  let K := Icc (c / 2) (3 * c / 2)
  let L := ((k : ℝ) + 2) * (c / 2) ^ (k + 1)
  let t₀ : ℝ × ℝ × ℝ := (0, 0, 0)
  let S : Set ((ℝ × ℝ × ℝ) × ℝ) := {a |
    a.1.2.2 * a.2 < 1 ∧ L < balanceSlope k a.1.1 a.1.2.1 a.1.2.2 a.2}
  have hc : 0 < c := limitScale_pos k
  have hL : 0 < L := by dsimp [L]; positivity
  have hnear : S ∈ 𝓝ˢ ({t₀} ×ˢ K) := by
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hteq : t = t₀ := Set.mem_singleton_iff.1 ht
    subst t
    have hdepth : ContinuousAt (fun a : (ℝ × ℝ × ℝ) × ℝ => a.1.2.2 * a.2) (t₀, y) := by
      fun_prop
    have hpowers : (c / 2) ^ (k + 1) ≤ y ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) hy.1 _
    have hLle : L ≤ ((k : ℝ) + 2) * y ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hpowers (by positivity)
    have hlimit : L < balanceSlope k 0 0 0 y := by
      rw [slope_at_origin]
      linarith
    have hA : ∀ᶠ a : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (t₀, y), a.1.2.2 * a.2 < 1 :=
      hdepth.tendsto.eventually (Iio_mem_nhds (by simp [t₀]))
    have hB : ∀ᶠ a : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (t₀, y),
        L < balanceSlope k a.1.1 a.1.2.1 a.1.2.2 a.2 :=
      (slope_continuousAt k y).tendsto.eventually (Ioi_mem_nhds hlimit)
    exact hA.and hB
  rw [isCompact_singleton.nhdsSet_prod_eq (show IsCompact K from isCompact_Icc),
    nhdsSet_singleton, Filter.mem_prod_iff] at hnear
  obtain ⟨U, hU, V, hV, hUV⟩ := hnear
  have hKV : K ⊆ V := by
    intro y hy
    exact mem_of_mem_nhds (mem_nhdsSet_iff_forall.1 hV y hy)
  change ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ y ∈ K,
    l e * y < 1 ∧ L < balanceSlope k (p e) (q e) (l e) y
  filter_upwards [(hp.prodMk_nhds (hq.prodMk_nhds hl)).eventually hU] with e he y hy
  have hmem : ((p e, q e, l e), y) ∈ U ×ˢ V := ⟨he, hKV hy⟩
  exact hUV hmem

/-- The exact rescaled pole and the first two integral terms give one truncated
root on a fixed interval around the leading root. -/
theorem eventually_unique_truncated_root (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) :
    let c := limitScale k
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃! y, y ∈ Icc (c / 2) (3 * c / 2) ∧
      truncatedBalance k (p e) (q e) (gapScale k (p e) (q e)) y = 0 := by
  let c := limitScale k
  let l := fun e => gapScale k (p e) (q e)
  let K := Icc (c / 2) (3 * c / 2)
  have hc : 0 < c := limitScale_pos k
  have hcp : c ^ (k + 2) = 2 * ((k : ℝ) + 1) := limitScale_pow k
  obtain ⟨hp, _, hl⟩ := gap_limits k hq hpq
  have hleft : 2 * (c / 2) ^ (k + 2) - 4 * ((k : ℝ) + 1) < 0 := by
    have h := pow_lt_pow_left₀ (show c / 2 < c by linarith) (by positivity) (by omega : k + 2 ≠ 0)
    linarith
  have hright : 0 < 2 * (3 * c / 2) ^ (k + 2) - 4 * ((k : ℝ) + 1) := by
    have h := pow_lt_pow_left₀ (show c < 3 * c / 2 by linarith) hc.le (by omega : k + 2 ≠ 0)
    linarith
  have hL := (truncatedBalance_tendsto k hp hq hl
    (tendsto_const_nhds (x := c / 2))).eventually (Iio_mem_nhds hleft)
  have hR := (truncatedBalance_tendsto k hp hq hl
    (tendsto_const_nhds (x := 3 * c / 2))).eventually (Ioi_mem_nhds hright)
  filter_upwards [eventually_uniform_balance_slope k hp hq hl, hL, hR] with e he hle hre
  let f := truncatedBalance k (p e) (q e) (l e)
  have hf (y : ℝ) (hy : y ∈ K) := truncatedBalance_hasDerivAt k (p e) (q e) (l e) y (he y hy).1
  have hcont : ContinuousOn f K := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f K := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun y hy => ?_
    have hy' : y ∈ K := interior_subset hy
    have hmin : 0 < ((k : ℝ) + 2) * (c / 2) ^ (k + 1) := by positivity
    exact (hf y hy').deriv ▸ hmin.trans (he y hy').2
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (by linarith : c / 2 ≤ 3 * c / 2) hcont
    (show (0 : ℝ) ∈ Icc (f (c / 2)) (f (3 * c / 2)) from ⟨hle.le, hre.le⟩)
  exact ⟨y, ⟨hy, hy0⟩, fun v hv => hmono.injOn hv.1 hy (hv.2.trans hy0.symm)⟩


private theorem tendsto_of_nonneg_power (k : ℕ) {y : ℝ → ℝ}
    (hy : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 ≤ y e)
    (hpow : Tendsto (fun e => y e ^ (k + 2)) (𝓝[>] 0) (𝓝 (2 * ((k : ℝ) + 1)))) :
    Tendsto y (𝓝[>] 0) (𝓝 (limitScale k)) := by
  have hr := (Real.continuousAt_rpow_const (2 * ((k : ℝ) + 1))
    (((k + 2 : ℕ) : ℝ)⁻¹) (Or.inr (by positivity))).tendsto.comp hpow
  refine hr.congr' ?_
  filter_upwards [hy] with e he
  exact Real.pow_rpow_inv_natCast he (by omega)

private theorem truncated_root_tendsto (k : ℕ) {p q w : ℝ → ℝ}
    (hp : Tendsto p (𝓝[>] 0) (𝓝 0)) (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hl : Tendsto (fun e => gapScale k (p e) (q e)) (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e)
    (hw : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      w e ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      truncatedBalance k (p e) (q e) (gapScale k (p e) (q e)) (w e) = 0) :
    Tendsto w (𝓝[>] 0) (𝓝 (limitScale k)) := by
  let c := limitScale k
  let l := fun e => gapScale k (p e) (q e)
  let x := fun e => l e * w e
  have hc : 0 < c := limitScale_pos k
  have hwpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 ≤ w e :=
    hw.mono fun _ h => (show 0 ≤ c / 2 by positivity).trans h.1.1
  have hxUpper : Tendsto (fun e => l e * (3 * c / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hl.mul_const (3 * c / 2)
  have hx : Tendsto x (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ hxUpper
    · filter_upwards [hpq, hwpos] with e he hw0
      exact mul_nonneg (gapScale_pos k he.1 he.2).le hw0
    · filter_upwards [hpq, hw] with e he hwe
      exact mul_le_mul_of_nonneg_left hwe.1.2 (gapScale_pos k he.1 he.2).le
  let B : ℝ × ℝ × ℝ → ℝ :=
    fun a => truncatedIntegral (k + 1) (a.1 * a.2.1) a.2.2
  let P : ℝ × ℝ × ℝ → ℝ := fun a => scaledPole a.1 a.2.1 k (1, a.2.2)
  have hcB : ContinuousAt B (0, 0, 0) := by
    unfold B truncatedIntegral depthPower
    fun_prop (disch := norm_num)
  have hcP : ContinuousAt P (0, 0, 0) := by
    unfold P scaledPole clusterDepth
    fun_prop (disch := norm_num)
  have hB : Tendsto (fun e => B (p e, q e, x e)) (𝓝[>] 0) (𝓝 2) := by
    have hB0 : B (0, 0, 0) = 2 := by simp [B, truncatedIntegral, depthPower]
    simpa only [Function.comp_def, hB0] using hcB.tendsto.comp (hp.prodMk_nhds (hq.prodMk_nhds hx))
  have hP : Tendsto (fun e => P (p e, q e, x e)) (𝓝[>] 0) (𝓝 (4 * ((k : ℝ) + 1))) := by
    have hP0 : P (0, 0, 0) = 4 * ((k : ℝ) + 1) := by simp [P, scaledPole, clusterDepth]
    simpa only [Function.comp_def, hP0] using hcP.tendsto.comp (hp.prodMk_nhds (hq.prodMk_nhds hx))
  apply tendsto_of_nonneg_power k hwpos
  have hratio := hP.div hB (by norm_num)
  rw [show (4 * ((k : ℝ) + 1)) / 2 = 2 * ((k : ℝ) + 1) by ring] at hratio
  refine hratio.congr' ?_
  filter_upwards [hw, hB.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))] with e he hbe
  exact ((eq_div_iff (show 0 < B (p e, q e, x e) from hbe).ne').2 (sub_eq_zero.mp he.2)).symm

private theorem balance_secant (k : ℕ) (p q l : ℝ) {a b x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hdom : ∀ v ∈ Icc a b, l * v < 1) :
    let f := truncatedBalance k p q l
    ∃ t ∈ Icc (min x y) (max x y), f y - f x = balanceSlope k p q l t * (y - x) := by
  let f := truncatedBalance k p q l
  let g := balanceSlope k p q l
  have hDer (v : ℝ) (hv : v ∈ Icc a b) : HasDerivAt f (g v) v :=
    truncatedBalance_hasDerivAt k p q l v (hdom v hv)
  have hs {x₁ y₁ : ℝ} (hx₁ : x₁ ∈ Icc a b) (hy₁ : y₁ ∈ Icc a b) (hxy : x₁ < y₁) :
      ∃ t ∈ Icc x₁ y₁, f y₁ - f x₁ = g t * (y₁ - x₁) := by
    have hsub : Icc x₁ y₁ ⊆ Icc a b := Icc_subset_Icc hx₁.1 hy₁.2
    have hcont : ContinuousOn f (Icc x₁ y₁) :=
      fun v hv => (hDer v (hsub hv)).continuousAt.continuousWithinAt
    obtain ⟨t, ht, hteq⟩ := exists_hasDerivAt_eq_slope f g hxy hcont
      (fun v hv => hDer v (hsub (Ioo_subset_Icc_self hv)))
    exact ⟨t, Ioo_subset_Icc_self ht, ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hteq).symm⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · simpa only [min_eq_left hxy.le, max_eq_right hxy.le] using hs hx hy hxy
  · exact ⟨x, by simp, by simp⟩
  · obtain ⟨t, ht, hteq⟩ := hs hy hx hyx
    refine ⟨t, by simpa only [min_eq_right hyx.le, max_eq_left hyx.le], ?_⟩
    change f y - f x = g t * (y - x)
    rw [← neg_sub (f x) (f y), hteq]
    ring

/-- The signed displacement of every actual odd-order zero from the root of
the truncated balance, divided by the threshold scale times the gap normalizer. -/
theorem moving_depth_root_displacement (k : ℕ) (hk : Odd k) (p q z w : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e)
    (hz : ∀ᶠ e in 𝓝[>] (0 : ℝ), z e ∈ Ioo 0 (clusterDepth (q e) 1) ∧
      NymanThreeEndpointThresholdScale.derivative (p e) (q e) k 1 (z e) = 0)
    (hw : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      w e ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      truncatedBalance k (p e) (q e) (gapScale k (p e) (q e)) (w e) = 0) :
    let C := 2 * ∑ j ∈ Finset.range (k + 3),
      ((k + 3 : ℕ) - j : ℝ) * ((Nat.centralBinom j : ℝ) / 4 ^ j)
    Tendsto (fun e =>
      (z e - gapScale k (p e) (q e) * w e) /
        (gapScale k (p e) (q e) * gapNormalizer (p e) (q e))) (𝓝[>] 0)
      (𝓝 (-limitScale k * C / (2 * ((k : ℝ) + 2)))) := by
  let c := limitScale k
  let l := fun e => gapScale k (p e) (q e)
  let N := fun e => gapNormalizer (p e) (q e)
  let y := fun e => z e / l e
  let K := Icc (c / 2) (3 * c / 2)
  let C := 2 * ∑ j ∈ Finset.range (k + 3),
    ((k + 3 : ℕ) - j : ℝ) * ((Nat.centralBinom j : ℝ) / 4 ^ j)
  let f := fun e => truncatedBalance k (p e) (q e) (l e)
  let g := fun e => balanceSlope k (p e) (q e) (l e)
  have hc : 0 < c := limitScale_pos k
  obtain ⟨hp, _, hl⟩ := gap_limits k hq hpq
  have hwlim : Tendsto w (𝓝[>] 0) (𝓝 c) := truncated_root_tendsto k hp hq hl hpq hw
  have hzPow := NymanVaryingEndpointThresholdScale.varying_threshold_scale k p q hq hpq hk z
    (by simpa only [clusterDepth, NymanThreeEndpointThresholdScale.derivative,
      NymanThreeEndpointThresholdScale.cluster, one_pow, one_mul] using hz)
  have hyPow : Tendsto (fun e => y e ^ (k + 2)) (𝓝[>] 0) (𝓝 (2 * ((k : ℝ) + 1))) := by
    refine hzPow.congr' ?_
    filter_upwards [hpq] with e he
    dsimp only [y, l]
    rw [div_pow, gapScale_pow k he.1 he.2, gapNormalizer]
  have hy : Tendsto y (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_of_nonneg_power k _ hyPow
    filter_upwards [hpq, hz] with e he hze
    exact div_nonneg hze.1.1.le (gapScale_pos k he.1 he.2).le
  have hyK : ∀ᶠ e in 𝓝[>] (0 : ℝ), y e ∈ K :=
    (hy.eventually
      (Ioo_mem_nhds (show c / 2 < c by linarith) (show c < 3 * c / 2 by linarith))).mono
      fun _ he => Ioo_subset_Icc_self he
  have hcorrection := NymanMovingDepthResolventCorrection.moving_depth_pole_limit k hk p q z hq hpq hz
  have hR : Tendsto (fun e =>
      (N e * (scaledPole (p e) (q e) k (1, z e) / z e ^ (k + 2)) -
        truncatedIntegral (k + 1) (p e * q e) (z e)) / N e) (𝓝[>] 0) (𝓝 C) := by
    refine hcorrection.congr' (Filter.Eventually.of_forall fun e => ?_)
    change _ = (_ - truncatedIntegral (k + 1) (p e * q e) (z e)) / N e
    rw [truncatedIntegral_eq]
    dsimp only [N, gapNormalizer]
    ring
  have hF : Tendsto (fun e => f e (y e) / N e) (𝓝[>] 0) (𝓝 (-(c ^ (k + 2) * C))) := by
    refine ((hy.pow (k + 2)).mul hR).neg.congr' ?_
    filter_upwards [hpq, hz] with e he hze
    have hl0 := (gapScale_pos k he.1 he.2).ne'
    have hx : l e * y e = z e := mul_div_cancel₀ _ hl0
    have hpow : y e ^ (k + 2) * N e = z e ^ (k + 2) := by
      have hN : l e ^ (k + 2) = N e := gapScale_pow k he.1 he.2
      rw [← hN, ← mul_pow, mul_comm, hx]
    have hpole : y e ^ (k + 2) *
        (N e * (scaledPole (p e) (q e) k (1, z e) / z e ^ (k + 2))) =
        scaledPole (p e) (q e) k (1, z e) := by
      rw [← mul_assoc, hpow, mul_div_cancel₀ _ (pow_ne_zero _ hze.1.1.ne')]
    change -(_ * ((_ - _) / N e)) =
      (y e ^ (k + 2) * truncatedIntegral _ _ (l e * y e) -
        scaledPole (p e) (q e) k (1, l e * y e)) / N e
    rw [hx, ← mul_div_assoc, mul_sub, hpole]
    ring
  let secant := fun e t => t ∈ Icc (min (w e) (y e)) (max (w e) (y e)) ∧
    f e (y e) - f e (w e) = g e t * (y e - w e)
  have hs : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ t, secant e t := by
    filter_upwards [hyK, hw, eventually_uniform_balance_slope k hp hq hl] with e hyE hwE he
    exact balance_secant k (p e) (q e) (l e) hwE.1 hyE fun v hv => (he v hv).1
  classical
  let t := fun e => if h : ∃ v, secant e v then h.choose else c
  have ht : ∀ᶠ e in 𝓝[>] (0 : ℝ), secant e (t e) :=
    hs.mono fun e he => by simpa only [t, dite_eq_left he] using he.choose_spec
  have htlim : Tendsto t (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [min_self] using hwlim.min hy)
      (by simpa only [max_self] using hwlim.max hy)
      (ht.mono fun _ h => h.1.1) (ht.mono fun _ h => h.1.2)
  have hglim : Tendsto (fun e => g e (t e)) (𝓝[>] 0)
      (𝓝 (2 * ((k : ℝ) + 2) * c ^ (k + 1))) := by
    simpa only [Function.comp_def, slope_at_origin, g] using
      (slope_continuousAt k c).tendsto.comp ((hp.prodMk_nhds (hq.prodMk_nhds hl)).prodMk_nhds htlim)
  have hpos : 0 < 2 * ((k : ℝ) + 2) * c ^ (k + 1) := by positivity
  have hquot := hF.div hglim hpos.ne'
  have hconst : -(c ^ (k + 2) * C) / (2 * ((k : ℝ) + 2) * c ^ (k + 1)) =
      -c * C / (2 * ((k : ℝ) + 2)) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    field_simp [hc.ne']
  rw [hconst] at hquot
  refine hquot.congr' ?_
  filter_upwards [ht, hw, hpq, hglim.eventually (Ioi_mem_nhds hpos)] with e hte hwe he hge
  have hN0 : N e ≠ 0 := (gapNormalizer_pos he.1 he.2).ne'
  have hl0 : l e ≠ 0 := (gapScale_pos k he.1 he.2).ne'
  have hg0 : g e (t e) ≠ 0 := (show 0 < g e (t e) from hge).ne'
  have hf := hte.2
  change f e (y e) - f e (w e) = _ at hf
  rw [show f e (w e) = 0 from hwe.2, sub_zero] at hf
  change (f e (y e) / N e) / (g e (t e)) = (z e - l e * w e) / (l e * N e)
  rw [hf]
  dsimp only [y]
  field_simp [hN0, hl0, hg0]

end D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement
