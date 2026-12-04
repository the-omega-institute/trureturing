/- GID: D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanQuarticRootDisplacement
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanQuarticRootDisplacement
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Read the fourth-order gap residual in the exact three-node pole balance. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanCubicRootDisplacement
import D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections

/-! The fourth-order gap residual determines the displacement from the cubic Nyman truncation. -/

set_option autoImplicit false

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement

open NymanCubicRootDisplacement
  (centered_integral_eq gapCorrection uniform_gap_correction quadraticGapIntegral)
open NymanHigherGapCorrections (higherRemainderMass gapMoment
  gapMoment_two gapRemainder gapRemainder_adjacent gapMoment_one gapRemainder_zero
  gapMoment_zero gapHalfIntegerMass gapDefect_integrable higherRemainder_integrable
  gapRemainder_bounds higherRemainderMass_two)
open NymanFiniteGapMovingDepth
  (depthRemainder depthRemainderMass depthQuadraticDefect depthRemainder_bound
    depthRemainder_difference integrable_depthRemainder)
open NymanDepthRemainderComparison
  (depthRemainder_compare depthRemainder_depth_lipschitz depthRemainderMass_compare
    depthRemainderMass_depth_lipschitz)
open NymanTruncatedBalanceDisplacement
open NymanThreeEndpointThresholdScale
  (clusterDepth derivative scaledIntegral scaledPole scaled_balance)
open NymanVaryingEndpointThresholdCorrection (odd_of_eligible_root root_tendsto_zero)
open NymanQuantitativeGapError (cauchyTail cauchyTail_integrable cauchyTail_mass)
open NymanCubicGapDefect (cubicGapMass cubicGapMass_bound)
open NymanMultipleGapCompensation (nodeFactor)

private theorem pairRemainder_two (p q : ℝ) {u : ℝ} (hu : 0 < u) :
    gapRemainder 2 1 (![p,q] : Fin 2 → ℝ) u =
      u^2*((p^2+q^2) - u^2*(1 - u^4/((u^2+p^2)*(u^2+q^2)))) := by
  let gaps : Fin 2 → ℝ := ![p,q]
  have h₀ := gapRemainder_adjacent 0 1 gaps hu
  have h₁ := gapRemainder_adjacent 1 1 gaps hu
  rw [gapMoment_zero, gapRemainder_zero 1 gaps hu] at h₀
  rw [gapMoment_one] at h₁
  change u^2 * (1 - nodeFactor gaps u) = gapRemainder 1 1 gaps u at h₀
  change u^2 * ((∑ i : Fin 2, (gaps i)^2) - gapRemainder 1 1 gaps u) =
    gapRemainder 2 1 gaps u at h₁
  change gapRemainder 2 1 gaps u = _
  rw [← h₁, ← h₀]
  simp only [gaps, nodeFactor, Fin.sum_univ_two, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, div_mul_div_comm]
  ring

private theorem pairHalfIntegerMass_two {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    gapHalfIntegerMass 2 1 (![p,q] : Fin 2 → ℝ) = 2*(q^7-p^7)/(q^2-p^2) := by
  let gaps : Fin 2 → ℝ := ![p,q]
  have hq : 0 < q := hp.trans_lt hpq
  have hden : 0 < q^2-p^2 := sub_pos.mpr (pow_lt_pow_left₀ hpq hp (by decide))
  have hpint := ((cauchyTail_integrable p).const_mul (p^6)).integrableOn (s := Ioi 0)
  have hqint := ((cauchyTail_integrable q).const_mul (q^6)).integrableOn (s := Ioi 0)
  have hpoint (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      gapMoment 2 1 gaps - gapRemainder 2 1 gaps u =
        (q^6*cauchyTail q u - p^6*cauchyTail p u)/(q^2-p^2) := by
    have hu' : 0 < u := hu
    have h₁ : 0 < u^2+p^2 := by positivity
    have h₂ : 0 < u^2+q^2 := by positivity
    rw [gapMoment_two, show gapRemainder 2 1 gaps u = _ from pairRemainder_two p q hu']
    change (((∑ i : Fin 2, (gaps i)^2)^2 + ∑ i : Fin 2, (gaps i)^4) / 2) -
      u^2*((p^2+q^2) - u^2*(1 - u^4/((u^2+p^2)*(u^2+q^2)))) =
      (q^6*cauchyTail q u - p^6*cauchyTail p u)/(q^2-p^2)
    simp only [Fin.sum_univ_two, gaps, Matrix.cons_val_zero, Matrix.cons_val_one, cauchyTail]
    field_simp [h₁.ne', h₂.ne', hden.ne']
    ring
  change (4 / Real.pi) * (∫ u in Ioi (0 : ℝ),
      gapMoment 2 1 gaps - gapRemainder 2 1 gaps u) = _
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_div,
    integral_sub hqint hpint, integral_const_mul, integral_const_mul,
    cauchyTail_mass, cauchyTail_mass, abs_of_nonneg hp, abs_of_pos hq]
  field_simp [Real.pi_ne_zero, hden.ne']
  ring


private theorem pairFourthResidual_bounds (m : ℕ) {a p q : ℝ}
    (ha : 0 < a) (hp : 0 ≤ p) (hpq : p < q) :
    let h := p^4+p^2*q^2+q^4
    let A := higherRemainderMass m 2 1 a (![p,q] : Fin 2 → ℝ)
    let C := depthRemainder m 4 a 0
    let J := depthRemainderMass m 4 a
    0 ≤ J - A / h ∧ J - A / h ≤ C * (7*q/3) := by
  dsimp only
  let gaps : Fin 2 → ℝ := ![p,q]
  let h := p^4+p^2*q^2+q^4
  let H := gapRemainder 2 1 gaps
  let D : ℝ → ℝ := fun u => h - H u
  let R : ℝ → ℝ := fun u => depthRemainder m 4 a (u^2)
  let C := depthRemainder m 4 a 0
  let A := higherRemainderMass m 2 1 a gaps
  let J := depthRemainderMass m 4 a
  let scale := 4 / Real.pi
  have hmoment : gapMoment 2 1 gaps = h := by
    rw [gapMoment_two]
    change (((∑ i : Fin 2, (gaps i)^2)^2 + ∑ i : Fin 2, (gaps i)^4) / 2) = h
    simp only [Fin.sum_univ_two, gaps, Matrix.cons_val_zero, Matrix.cons_val_one, h]
    ring
  have hD : IntegrableOn D (Ioi 0) := by
    simpa only [hmoment, D, H] using gapDefect_integrable 2 1 gaps
  have hR : IntegrableOn R (Ioi 0) := integrable_depthRemainder m 3 ha
  have hH : IntegrableOn (fun u => H u * R u) (Ioi 0) := higherRemainder_integrable m 2 1 ha gaps
  have hDR : IntegrableOn (fun u => D u * R u) (Ioi 0) := by
    have hh := (hR.const_mul h).sub hH
    refine hh.congr (Filter.Eventually.of_forall ?_)
    intro u
    change h * R u - H u * R u = (h - H u) * R u
    ring
  have hx (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ D u ∧ 0 ≤ R u ∧ R u ≤ C := by
    have hu0 : 0 < u := hu
    have hD0 : 0 ≤ D u := by
      rw [show D u = h - H u from rfl, ← hmoment]
      exact sub_nonneg.mpr (gapRemainder_bounds 2 1 gaps hu0).2
    have hR0 := (depthRemainder_bound m 3 ha (sq_pos_of_pos hu0)).1
    have hR5 := (depthRemainder_bound m 4 ha (sq_pos_of_pos hu0)).1
    have hdiff := depthRemainder_difference m 4 ha (sq_nonneg u)
    have hC : R u ≤ C := by
      change depthRemainder m 4 a (u^2) ≤ depthRemainder m 4 a 0
      exact sub_nonneg.mp (hdiff ▸ mul_nonneg (sq_nonneg u) hR5)
    exact ⟨hD0, hR0, hC⟩
  have hC0 : 0 ≤ C := (hx 1 (by norm_num)).2.1.trans (hx 1 (by norm_num)).2.2
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hE : h * J - A = scale * (∫ u in Ioi (0 : ℝ), D u * R u) := by
    change h * (scale * (∫ u in Ioi (0 : ℝ), R u)) -
      scale * (∫ u in Ioi (0 : ℝ), H u * R u) = _
    simp_rw [show ∀ u, D u * R u = h * R u - H u * R u by intro u; dsimp [D]; ring]
    rw [integral_sub (hR.const_mul h) hH, integral_const_mul]
    ring
  have hK : scale * (∫ u in Ioi (0 : ℝ), D u) = 2*(q^7-p^7)/(q^2-p^2) := by
    rw [show (scale * (∫ u in Ioi (0 : ℝ), D u)) = gapHalfIntegerMass 2 1 gaps by
      simp only [gapHalfIntegerMass, scale, D, H, hmoment] ]
    exact pairHalfIntegerMass_two hp hpq
  have hpos : 0 ≤ h * J - A := by
    rw [hE]
    exact mul_nonneg hscale (setIntegral_nonneg measurableSet_Ioi
      (fun u hu => mul_nonneg (hx u hu).1 (hx u hu).2.1))
  have hle : h * J - A ≤ C * (2*(q^7-p^7)/(q^2-p^2)) := by
    rw [hE, ← hK]
    have hi := setIntegral_mono_on hDR (hD.const_mul C) measurableSet_Ioi
      (fun u hu => by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hx u hu).2.2 (hx u hu).1)
    rw [integral_const_mul] at hi
    simpa only [mul_left_comm scale C] using mul_le_mul_of_nonneg_left hi hscale
  have hh : 0 < h := by
    dsimp [h]
    have hq := hp.trans_lt hpq
    positivity
  have hf : J - A / h = (h * J - A) / h := by field_simp [hh.ne']
  have h6 : 0 < q^6-p^6 := sub_pos.mpr (pow_lt_pow_left₀ hpq hp (by decide))
  have hbound : (2*(q^7-p^7)/(q^2-p^2)) / h ≤ 7*q/3 := by
    rw [div_div, show (q^2-p^2)*h = q^6-p^6 by dsimp [h]; ring]
    apply (div_le_iff₀ h6).2
    have hq : 0 < q := hp.trans_lt hpq
    have hb : 0 ≤ (q-p)^2 * (q^5+2*q^4*p+3*q^3*p^2+4*q^2*p^3+5*q*p^4+6*p^5) := by
      positivity
    nlinarith only [hb]
  change 0 ≤ J - A / h ∧ J - A / h ≤ C * (7*q/3)
  rw [hf]
  refine ⟨div_nonneg hpos hh.le, ?_⟩
  calc
    _ ≤ C * ((2*(q^7-p^7)/(q^2-p^2)) / h) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hle hh.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hC0


/-- The normalized fourth-order two-gap residual converges to the fourth remainder mass
at any positive limiting depth. -/
theorem pairFourthResidual_tendsto {ι : Type*} {l : Filter ι}
    (m : ℕ) (p q a : ι → ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : Tendsto a l (𝓝 a₀)) (hq : Tendsto q l (𝓝 0))
    (hpq : ∀ᶠ t in l, 0 ≤ p t ∧ p t < q t) :
    Tendsto (fun t => higherRemainderMass m 2 1 (a t) (![p t, q t] : Fin 2 → ℝ) /
      ((p t)^4 + (p t)^2*(q t)^2 + (q t)^4)) l (𝓝 (depthRemainderMass m 4 a₀)) := by
  let lo := a₀ / 2
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hl₀ : lo < a₀ := by dsimp [lo]; linarith
  have hal : ∀ᶠ t in l, lo ≤ a t :=
    (ha.eventually (Ioi_mem_nhds hl₀)).mono (fun _ h => (mem_Ioi.mp h).le)
  let J := depthRemainderMass m 4
  let C (a : ℝ) := depthRemainder m 4 a 0
  let A (t : ι) := higherRemainderMass m 2 1 (a t) (![p t,q t] : Fin 2 → ℝ)
  let h (t : ι) := (p t)^4 + (p t)^2*(q t)^2 + (q t)^4
  let L := ((m + 3 + 1 : ℕ) : ℝ) * J lo / lo
  have hJ : Tendsto (fun t => J (a t)) l (𝓝 (J a₀)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht := (tendsto_iff_dist_tendsto_zero.mp ha).const_mul L
    rw [mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [hal] with t ht
    simpa only [Real.dist_eq, J, L] using
      depthRemainderMass_depth_lipschitz m 3 hlo ht hl₀.le
  have herr : Tendsto (fun t => J (a t) - A t / h t) l (𝓝 0) := by
    have ht := hq.const_mul (C lo * (7/3))
    rw [mul_zero] at ht
    have he : ∀ᶠ t in l, 0 ≤ J (a t) - A t / h t ∧
      J (a t) - A t / h t ≤ C lo * (7/3) * q t := by
      filter_upwards [hal, hpq] with t ht htq
      have hx := pairFourthResidual_bounds m (hlo.trans_le ht) htq.1 htq.2
      refine ⟨hx.1, hx.2.trans ?_⟩
      have hc := (depthRemainder_compare hlo ht (show (0:ℝ) ≤ 0 by exact le_rfl) m 4).2.1
      have hhq := htq.1.trans_lt htq.2
      calc
        _ ≤ C lo * (7 * q t / 3) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring
    exact squeeze_zero' (he.mono fun _ ht => ht.1) (he.mono fun _ ht => ht.2) (by simpa using ht)
  have hf := hJ.sub herr
  rw [sub_zero] at hf
  refine hf.congr (fun t => ?_)
  change J (a t) - (J (a t) - A t / h t) = A t / h t
  ring

private def HasUniformGapCorrectionBound (correction : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ {p q : ℝ}, |p| ≤ 1 → |q| ≤ 1 →
    ∀ {a b : ℝ}, a ∈ Icc (1 / 2 : ℝ) (3 / 2) → b ∈ Icc (1 / 2 : ℝ) (3 / 2) →
      |correction p q a| ≤ A ∧
      |correction p q a - correction p q b| ≤ B * |a - b|

private noncomputable def rescaledGapCorrection
    (correction : ℝ → ℝ → ℝ → ℝ) (k : ℕ) (p q l y : ℝ) : ℝ :=
  y ^ (k + 2) * correction p q (1 - l * y)

private theorem bounded_rescaledGapCorrection
    (correction : ℝ → ℝ → ℝ → ℝ) (hbound : HasUniformGapCorrectionBound correction)
    (k : ℕ) :
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ {p q l : ℝ}, |p| ≤ 1 → |q| ≤ 1 → 0 ≤ l → l ≤ 1 → l * (3 * c / 2) ≤ 1 / 2 →
      ∀ {x y : ℝ}, x ∈ band → y ∈ band →
        |rescaledGapCorrection correction k p q l x| ≤ A ∧
        |rescaledGapCorrection correction k p q l x - rescaledGapCorrection correction k p q l y| ≤
          B * |x - y| := by
  dsimp only
  let c := limitScale k
  let R := 3 * c / 2
  let D : ℝ := ((k + 2 : ℕ) : ℝ) * R ^ (k + 1)
  let P := R ^ (k + 2)
  have hc := limitScale_pos k
  have hR : 0 ≤ R := by dsimp [R, c]; positivity
  obtain ⟨A, B, hA, hB, hAB⟩ := hbound
  refine ⟨P * A, D * A + P * B, by dsimp [P]; positivity,
    by dsimp [D, P]; positivity, ?_⟩
  intro p q l hp hq hl0 hl1 hlR x y hx hy
  have hx0 : 0 ≤ x := (show 0 ≤ c / 2 by positivity).trans hx.1
  have hy0 : 0 ≤ y := (show 0 ≤ c / 2 by positivity).trans hy.1
  have ha (z : ℝ) (hz0 : 0 ≤ z) (hzR : z ≤ R) :
      1 - l * z ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    have hprod := mul_le_mul_of_nonneg_left hzR hl0
    have hupper : l * R ≤ 1 / 2 := hlR
    exact ⟨by linarith, by linarith [mul_nonneg hl0 hz0]⟩
  have hax := ha x hx0 hx.2
  have hay := ha y hy0 hy.2
  let U (z : ℝ) := correction p q (1 - l * z)
  have hUx : |U x| ≤ A := (hAB hp hq hax hax).1
  have hUy : |U y| ≤ A := (hAB hp hq hay hay).1
  have hU : |U x - U y| ≤ B * |x - y| := by
    have h := (hAB hp hq hax hay).2
    rw [show 1 - l * x - (1 - l * y) = -l * (x - y) by ring,
      abs_mul, abs_neg, abs_of_nonneg hl0] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hl1) hB)
  have hpow (z : ℝ) (hz0 : 0 ≤ z) (hzR : z ≤ R) : |z ^ (k + 2)| ≤ P := by
    rw [abs_of_nonneg (pow_nonneg hz0 _)]
    exact pow_le_pow_left₀ hz0 hzR _
  have hdiff : |x ^ (k + 2) - y ^ (k + 2)| ≤ D * |x - y| := by
    have h := abs_pow_sub_pow_le (a := x) (b := y) (n := k + 2)
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0, show k + 2 - 1 = k + 1 by omega] at h
    calc
      _ ≤ |x - y| * (↑(k + 2 : ℕ) : ℝ) * max x y ^ (k + 1) := h
      _ ≤ |x - y| * (↑(k + 2 : ℕ) : ℝ) * R ^ (k + 1) := by
        gcongr
        exact max_le hx.2 hy.2
      _ = _ := by dsimp only [D]; ring
  constructor
  · change |x ^ (k + 2) * U x| ≤ P * A
    rw [abs_mul]
    exact mul_le_mul (hpow x hx0 hx.2) hUx (abs_nonneg _) (pow_nonneg hR _)
  · change |x ^ (k + 2) * U x - y ^ (k + 2) * U y| ≤ (D * A + P * B) * |x - y|
    rw [show x ^ (k + 2) * U x - y ^ (k + 2) * U y =
        (x ^ (k + 2) - y ^ (k + 2)) * U x + y ^ (k + 2) * (U x - U y) by ring]
    calc
      _ ≤ |(x ^ (k + 2) - y ^ (k + 2)) * U x| + |y ^ (k + 2) * (U x - U y)| :=
        abs_add_le _ _
      _ ≤ (D * |x - y|) * A + P * (B * |x - y|) := by
        simp only [abs_mul]
        gcongr
        exact hpow y hy0 hy.2
      _ = _ := by ring

private noncomputable def correctedGapBalance (correction : ℝ → ℝ → ℝ → ℝ)
    (k : ℕ) (p q l y : ℝ) : ℝ :=
  truncatedBalance k p q l y + gapNormalizer p q * rescaledGapCorrection correction k p q l y

private theorem eventually_uniform_rescaledGapCorrection
    (correction : ℝ → ℝ → ℝ → ℝ) (hbound : HasUniformGapCorrectionBound correction)
    (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) :
    let l := fun t => gapScale k (p t) (q t)
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    let g t := rescaledGapCorrection correction k (p t) (q t) (l t)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ band, ∀ y ∈ band,
      |g t x| ≤ A ∧ |g t x - g t y| ≤ B * |x - y| := by
  let l := fun t => gapScale k (p t) (q t)
  let R := 3 * limitScale k / 2
  obtain ⟨hp, _, hl⟩ := gap_limits k hq hpq
  obtain ⟨A, B, hA, hB, h⟩ := bounded_rescaledGapCorrection correction hbound k
  have hp1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |p t| ≤ 1 := by
    have H := hp.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
    exact H.mono fun _ ht => le_of_lt ht
  have hq1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |q t| ≤ 1 := by
    have H := hq.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
    exact H.mono fun _ ht => le_of_lt ht
  have hl1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), l t ≤ 1 :=
    (hl.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
      fun _ ht => le_of_lt ht
  have hlR : ∀ᶠ t in 𝓝[>] (0 : ℝ), l t * R ≤ 1 / 2 := by
    have H := hl.mul_const R
    rw [zero_mul] at H
    exact (H.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ ht => le_of_lt ht
  refine ⟨A, B, hA, hB, ?_⟩
  filter_upwards [hpq, hp1, hq1, hl1, hlR] with t ht hpt hqt hlt hRt
  intro x hx y hy
  exact h hpt hqt (gapScale_pos k ht.1 ht.2).le hlt hRt hx hy

private theorem corrected_gap_balance_on_band
    (correction : ℝ → ℝ → ℝ → ℝ) (hbound : HasUniformGapCorrectionBound correction)
    (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) :
    let l := fun t => gapScale k (p t) (q t)
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    let f t := correctedGapBalance correction k (p t) (q t) (l t)
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn (f t) band ∧ StrictMonoOn (f t) band) ∧
    (∀ v ∈ band, Tendsto (fun t => f t v) (𝓝[>] 0)
      (𝓝 (2 * v ^ (k + 2) - 4 * ((k : ℝ) + 1)))) := by
  let l := fun t => gapScale k (p t) (q t)
  let N := fun t => gapNormalizer (p t) (q t)
  let c := limitScale k
  let band := Icc (c / 2) (3 * c / 2)
  let L := ((k : ℝ) + 2) * (c / 2) ^ (k + 1)
  let f t := truncatedBalance k (p t) (q t) (l t)
  let g t := rescaledGapCorrection correction k (p t) (q t) (l t)
  have hc := limitScale_pos k
  have hL : 0 < L := by dsimp [L, c]; positivity
  obtain ⟨hp, hN, hl⟩ := gap_limits k hq hpq
  obtain ⟨A, B, hA, hB, hcorr⟩ :=
    eventually_uniform_rescaledGapCorrection correction hbound k p q hq hpq
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), N t * B < L := by
    have H := hN.mul_const B
    rw [zero_mul] at H
    exact H.eventually (Iio_mem_nhds hL)
  have hSlope := eventually_uniform_balance_slope k hp hq hl
  constructor
  · filter_upwards [hpq, hcorr, hsmall, hSlope] with t ht hg hs hd
    have hfg : ContinuousOn (f t) band := fun x hx =>
      (truncatedBalance_hasDerivAt k (p t) (q t) (l t) x
        (hd x hx).1).continuousAt.continuousWithinAt
    have hglip : LipschitzOnWith ⟨B, hB⟩ (g t) band :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [Real.dist_eq, Real.dist_eq]
        change |g t x - g t y| ≤ B * |x - y|
        exact (hg x hx y hy).2
    refine ⟨hfg.add (continuousOn_const.mul hglip.continuousOn), ?_⟩
    intro x hx y hy hxy
    have hn : 0 < N t := by
      unfold N gapNormalizer
      exact mul_pos (mul_pos ht.1 (ht.1.trans ht.2)) (add_pos ht.1 (ht.1.trans ht.2))
    obtain ⟨v, hv, hvEq⟩ := balance_secant k (p t) (q t) (l t) hx hy
      (fun w hw => (hd w hw).1)
    rw [min_eq_left hxy.le, max_eq_right hxy.le] at hv
    have hv' : v ∈ band := ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩
    have h₁ := mul_lt_mul_of_pos_right (hd v hv').2 (sub_pos.mpr hxy)
    change f t y - f t x = _ at hvEq
    rw [← hvEq] at h₁
    have hdiff := (hg y hy x hx).2
    rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)] at hdiff
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hdiff).1 hn.le
    change f t x + N t * g t x < f t y + N t * g t y
    nlinarith only [h₁, h₂, mul_pos (sub_pos.mpr hs) (sub_pos.mpr hxy)]
  · intro v hv
    have hzero : Tendsto (fun t => N t * g t v) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have H := hN.abs.mul_const A
      rw [abs_zero, zero_mul] at H
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ H
      filter_upwards [hcorr] with t ht
      rw [Real.dist_eq, sub_zero, abs_mul]
      exact mul_le_mul_of_nonneg_left (ht v hv v hv).1 (abs_nonneg _)
    change Tendsto (fun t => f t v + N t * g t v) (𝓝[>] 0) _
    simpa only [add_zero] using (truncatedBalance_tendsto k hp hq hl tendsto_const_nhds).add hzero

private theorem eventually_unique_corrected_gap_root (correction : ℝ → ℝ → ℝ → ℝ)
    (hbound : HasUniformGapCorrectionBound correction)
    (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) :
    let c := limitScale k
    let f t := correctedGapBalance correction k (p t) (q t) (gapScale k (p t) (q t))
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ Ioo (c / 2) (3 * c / 2), f t y = 0 ∧
      ∀ z ∈ Icc (c / 2) (3 * c / 2), f t z = 0 → z = y := by
  let c := limitScale k
  let lo := c / 2
  let hi := 3 * c / 2
  let f t := correctedGapBalance correction k (p t) (q t) (gapScale k (p t) (q t))
  have hc : 0 < c := limitScale_pos k
  have hcp : c ^ (k + 2) = 2 * ((k : ℝ) + 1) := limitScale_pow k
  have hband : lo ≤ hi := by dsimp [lo, hi]; linarith
  have hleft : 2 * lo ^ (k + 2) - 4 * ((k : ℝ) + 1) < 0 := by
    have h := pow_lt_pow_left₀ (show lo < c by dsimp [lo]; linarith)
      (show 0 ≤ lo by dsimp [lo]; positivity) (by omega : k + 2 ≠ 0)
    linarith
  have hright : 0 < 2 * hi ^ (k + 2) - 4 * ((k : ℝ) + 1) := by
    have h := pow_lt_pow_left₀ (show c < hi by dsimp [hi]; linarith) hc.le
      (by omega : k + 2 ≠ 0)
    linarith
  obtain ⟨hmono, hlim⟩ := corrected_gap_balance_on_band correction hbound k p q hq hpq
  filter_upwards [hmono, (hlim lo ⟨le_rfl, hband⟩).eventually (Iio_mem_nhds hleft),
    (hlim hi ⟨hband, le_rfl⟩).eventually (Ioi_mem_nhds hright)] with t ht hl hr
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hband ht.1
    (show (0 : ℝ) ∈ Icc (f t lo) (f t hi) from ⟨hl.le, hr.le⟩)
  have hylo : lo < y := by
    refine lt_of_le_of_ne hy.1 ?_
    intro he
    have : f t lo = 0 := he ▸ hy0
    exact hl.ne this
  have hyhi : y < hi := by
    refine lt_of_le_of_ne hy.2 ?_
    intro he
    have : f t hi = 0 := he ▸ hy0
    exact hr.ne' this
  exact ⟨y, ⟨hylo, hyhi⟩, hy0, fun z hz hz0 => ht.2.injOn hz hy (hz0.trans hy0.symm)⟩

open NymanTruncatedBalanceDisplacement
  (gapScale_pow balanceSlope slope_continuousAt slope_at_origin tendsto_of_nonneg_power)

private theorem corrected_gap_root_tendsto (correction : ℝ → ℝ → ℝ → ℝ)
    (hbound : HasUniformGapCorrectionBound correction) (k : ℕ) (p q w : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t)
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      correctedGapBalance correction k (p t) (q t) (gapScale k (p t) (q t)) (w t) = 0) :
    Tendsto w (𝓝[>] 0) (𝓝 (limitScale k)) := by
  let c := limitScale k
  let lo := c / 2
  let hi := 3 * c / 2
  have hc : 0 < c := limitScale_pos k
  have hcp : c ^ (k + 2) = 2 * ((k : ℝ) + 1) := limitScale_pow k
  have hlc : lo < c := by dsimp [lo]; linarith
  have hch : c < hi := by dsimp [hi]; linarith
  have hlo : 0 ≤ lo := by dsimp [lo]; positivity
  obtain ⟨hmono, hlim⟩ := corrected_gap_balance_on_band correction hbound k p q hq hpq
  apply tendsto_order.2
  constructor
  · intro a ha
    let v := max a lo
    have hvc : v < c := max_lt ha hlc
    have hv : v ∈ Icc lo hi := ⟨le_max_right _ _, hvc.le.trans hch.le⟩
    have hneg : 2 * v ^ (k + 2) - 4 * ((k : ℝ) + 1) < 0 := by
      have h := pow_lt_pow_left₀ hvc (hlo.trans hv.1) (by omega : k + 2 ≠ 0)
      linarith
    filter_upwards [hw, hmono, (hlim v hv).eventually (Iio_mem_nhds hneg)] with t ht hm hsign
    apply (le_max_left a lo).trans_lt
    by_contra! h
    have hle := hm.2.monotoneOn ht.1 hv h
    rw [ht.2] at hle
    exact (not_le.mpr hsign) hle
  · intro b hb
    let v := min b hi
    have hcv : c < v := lt_min hb hch
    have hv : v ∈ Icc lo hi := ⟨hlc.le.trans hcv.le, min_le_right _ _⟩
    have hpos : 0 < 2 * v ^ (k + 2) - 4 * ((k : ℝ) + 1) := by
      have h := pow_lt_pow_left₀ hcv hc.le (by omega : k + 2 ≠ 0)
      linarith
    filter_upwards [hw, hmono, (hlim v hv).eventually (Ioi_mem_nhds hpos)] with t ht hm hsign
    apply lt_of_lt_of_le _ (min_le_left b hi)
    by_contra! h
    have hle := hm.2.monotoneOn hv ht.1 h
    rw [ht.2] at hle
    exact (not_le.mpr hsign) hle

private theorem corrected_gap_displacement
    (correction : ℝ → ℝ → ℝ → ℝ) (hbound : HasUniformGapCorrectionBound correction)
    (k : ℕ) (p q y w scale : ℝ → ℝ) (value : ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t)
    (hy : Tendsto y (𝓝[>] 0) (𝓝 (limitScale k)))
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      correctedGapBalance correction k (p t) (q t) (gapScale k (p t) (q t)) (w t) = 0)
    (hF : Tendsto (fun t => correctedGapBalance correction k (p t) (q t)
      (gapScale k (p t) (q t)) (y t) / scale t) (𝓝[>] 0) (𝓝 value)) :
    Tendsto (fun t => (y t - w t) / scale t) (𝓝[>] 0)
      (𝓝 (value / (2 * ((k : ℝ) + 2) * limitScale k ^ (k + 1)))) := by
  let c := limitScale k
  change Tendsto y (𝓝[>] 0) (𝓝 c) at hy
  let l t := gapScale k (p t) (q t)
  let N t := gapNormalizer (p t) (q t)
  let band := Icc (c / 2) (3 * c / 2)
  let F t := correctedGapBalance correction k (p t) (q t) (l t)
  let f t := truncatedBalance k (p t) (q t) (l t)
  let g t := rescaledGapCorrection correction k (p t) (q t) (l t)
  have hc : 0 < c := limitScale_pos k
  obtain ⟨hp, hN, hl⟩ := gap_limits k hq hpq
  have hNpos {t : ℝ} (ht : 0 < p t ∧ p t < q t) : 0 < N t := by
    have hqt := ht.1.trans ht.2
    exact mul_pos (mul_pos ht.1 hqt) (add_pos ht.1 hqt)
  have hwlim : Tendsto w (𝓝[>] 0) (𝓝 c) :=
    corrected_gap_root_tendsto correction hbound k p q w hq hpq hw
  have hyband : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t ∈ band :=
    (hy.eventually
      (Ioo_mem_nhds (show c / 2 < c by linarith) (show c < 3 * c / 2 by linarith))).mono
      fun _ ht => Ioo_subset_Icc_self ht
  let secant t v := v ∈ Icc (min (w t) (y t)) (max (w t) (y t)) ∧
    f t (y t) - f t (w t) = balanceSlope k (p t) (q t) (l t) v * (y t - w t)
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ v, secant t v := by
    filter_upwards [hw, hyband, eventually_uniform_balance_slope k hp hq hl] with t hwt hyt hst
    exact balance_secant k (p t) (q t) (l t) hwt.1 hyt fun v hv => (hst v hv).1
  classical
  let v t := if h : ∃ b, secant t b then h.choose else c
  have hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), secant t (v t) :=
    hs.mono fun _ ht => by simpa only [v, dite_eq_left ht] using ht.choose_spec
  have hvlim : Tendsto v (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [min_self] using hwlim.min hy)
      (by simpa only [max_self] using hwlim.max hy)
      (hv.mono fun _ h => h.1.1) (hv.mono fun _ h => h.1.2)
  let slope t := balanceSlope k (p t) (q t) (l t) (v t)
  let D := 2 * ((k : ℝ) + 2) * c ^ (k + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hslim : Tendsto slope (𝓝[>] 0) (𝓝 D) := by
    simpa only [Function.comp_def, slope_at_origin, slope, D] using
      (slope_continuousAt k c).tendsto.comp ((hp.prodMk_nhds (hq.prodMk_nhds hl)).prodMk_nhds hvlim)
  let r t := N t * (g t (y t) - g t (w t)) / (y t - w t)
  obtain ⟨A, B, _, hB, hcorr⟩ :=
    eventually_uniform_rescaledGapCorrection correction hbound k p q hq hpq
  have hrlim : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    have hbound := hN.mul_const B
    rw [zero_mul] at hbound
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbound
    filter_upwards [hpq, hw, hyband, hcorr] with t ht hwt hyt hct
    rw [Real.dist_eq, sub_zero]
    by_cases h : y t = w t
    · simpa [r, h] using mul_nonneg (hNpos ht).le hB
    · have hd : 0 < |y t - w t| := abs_pos.mpr (sub_ne_zero.mpr h)
      dsimp only [r]
      rw [abs_div, abs_mul, abs_of_pos (hNpos ht), div_le_iff₀ hd, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hct (y t) hyt (w t) hwt.1).2 (hNpos ht).le
  have htotal := hslim.add hrlim
  rw [add_zero] at htotal
  have hquot := hF.div htotal hD.ne'
  refine hquot.congr' ?_
  filter_upwards [hw, hv, htotal.eventually (Ioi_mem_nhds hD)] with t hwt hvt hst
  have hs0 : slope t + r t ≠ 0 := (show 0 < slope t + r t from hst).ne'
  have hr : r t * (y t - w t) = N t * (g t (y t) - g t (w t)) := by
    by_cases h : y t = w t
    · simp [r, h]
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have hdiff : F t (y t) = (slope t + r t) * (y t - w t) := by
    have hw0 : f t (w t) + N t * g t (w t) = 0 := hwt.2
    have hsec : f t (y t) - f t (w t) = slope t * (y t - w t) := hvt.2
    change f t (y t) + N t * g t (y t) = _
    linear_combination hsec + hw0 - hr
  change (F t (y t) / scale t) / (slope t + r t) = _
  rw [hdiff, div_div, mul_comm (scale t), mul_div_mul_left _ _ hs0]

private noncomputable def cubicGapIntegral (k : ℕ) (p q x : ℝ) : ℝ :=
  quadraticGapIntegral k p q x -
    gapNormalizer p q * (depthRemainder (k + 1) 3 (1 - x) 0 * cubicGapMass (![p, q] : Fin 2 → ℝ))

private theorem cubic_gap_integral_exact (k : ℕ) {p q x : ℝ} (hp : 0 < p) (hpq : p < q)
    (hx : x ≤ 1 / 2) :
    cubicGapIntegral k p q x - gapNormalizer p q * scaledIntegral p q k (1,x) =
      -(gapNormalizer p q * higherRemainderMass (k+1) 2 1 (1-x) (![p,q] : Fin 2 → ℝ)) := by
  have ha : 0 < 1-x := by linarith
  let gaps : Fin 2 → ℝ := ![p,q]
  let N := gapNormalizer p q
  have hN : N ≠ 0 := by
    dsimp [N, gapNormalizer]
    exact (mul_pos (mul_pos hp (hp.trans hpq)) (add_pos hp (hp.trans hpq))).ne'
  have hI := (div_eq_iff hN).mp (centered_integral_eq k hp hpq hx)
  have h := higherRemainderMass_two (k+1) 1 ha gaps
  change higherRemainderMass (k+1) 2 1 (1-x) gaps =
    depthRemainder (k+1) 3 (1-x) 0 * cubicGapMass gaps -
      (depthRemainderMass (k+1) 3 (1-x) * (∑ i : Fin 2, (gaps i)^2) -
        depthQuadraticDefect (k+1) (1-x) gaps) at h
  rw [show (∑ i : Fin 2, (gaps i)^2) = p^2+q^2 by
    simp only [gaps, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]] at h
  unfold cubicGapIntegral quadraticGapIntegral gapCorrection
  unfold depthQuadraticDefect at h
  change _ = - (N * higherRemainderMass (k+1) 2 1 (1-x) gaps)
  linear_combination -hI + N * h

private theorem quartic_gap_balance_limit (k : ℕ) (p q z : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ Ioo 0 (clusterDepth (q t) 1) ∧
      derivative (p t) (q t) k 1 (z t) = 0) :
    let N t := gapNormalizer (p t) (q t)
    let h t := (p t)^4 + (p t)^2*(q t)^2 + (q t)^4
    Tendsto (fun t => (cubicGapIntegral k (p t) (q t) (z t) -
        N t * (scaledPole (p t) (q t) k (1,z t) / (z t)^(k+2))) / (N t * h t))
      (𝓝[>] 0) (𝓝 (-depthRemainderMass (k+1) 4 1)) := by
  dsimp only
  let N t := gapNormalizer (p t) (q t)
  let a t := 1 - z t
  obtain ⟨e, he, hze⟩ := (hpq.and hz).exists
  have hk : Odd k := odd_of_eligible_root he.1 he.2 k hze.1 hze.2
  have hz0 := root_tendsto_zero k hk p q z hq hpq hz
  have ha : Tendsto a (𝓝[>] 0) (𝓝 1) := by
    simpa only [a, sub_zero] using tendsto_const_nhds.sub hz0
  have hA := (pairFourthResidual_tendsto (k+1) p q a (by norm_num) ha hq
    (hpq.mono fun _ h => ⟨h.1.le,h.2⟩)).neg
  refine hA.congr' ?_
  have hsmall := hz0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hpq, hz, hsmall] with t ht hzt hsmall
  have hq0 : 0 < q t := ht.1.trans ht.2
  have hN : N t ≠ 0 := (mul_pos (mul_pos ht.1 hq0) (add_pos ht.1 hq0)).ne'
  have hbal := scaled_balance ht.1 ht.2 zero_lt_one k hk hzt.1
  simp only [hzt.2, one_pow, one_mul, mul_zero] at hbal
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hread := sub_eq_zero.mp ((mul_eq_zero.mp hbal.symm).resolve_left hfac)
  have hpole : scaledPole (p t) (q t) k (1,z t) / (z t)^(k+2) =
      scaledIntegral (p t) (q t) k (1,z t) :=
    (div_eq_iff (pow_ne_zero _ hzt.1.1.ne')).2 (hread.trans (mul_comm _ _))
  rw [hpole, cubic_gap_integral_exact k ht.1 ht.2 hsmall.le]
  change -(higherRemainderMass (k+1) 2 1 (a t) (![p t,q t] : Fin 2 → ℝ) /
    ((p t)^4+(p t)^2*(q t)^2+(q t)^4)) = _
  rw [neg_div, mul_div_mul_left _ _ hN]


private noncomputable def cubicGapCorrection (m : ℕ) (p q a : ℝ) : ℝ :=
  gapCorrection m p q a - depthRemainder m 3 a 0 * cubicGapMass (![p,q] : Fin 2 → ℝ)

private theorem uniform_cubic_gap_correction (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ {p q : ℝ}, |p| ≤ 1 → |q| ≤ 1 →
      ∀ {a b : ℝ}, a ∈ Icc (1 / 2 : ℝ) (3 / 2) → b ∈ Icc (1 / 2 : ℝ) (3 / 2) →
        |cubicGapCorrection m p q a| ≤ A ∧
        |cubicGapCorrection m p q a - cubicGapCorrection m p q b| ≤ B * |a - b| := by
  let lo : ℝ := 1/2
  have hlo : 0 < lo := by norm_num [lo]
  let C (x : ℝ) := depthRemainder m 3 x 0
  let L := ((m + 3 : ℕ) : ℝ) * C lo / lo
  have hC₀ : 0 ≤ C lo := (depthRemainder_compare hlo le_rfl le_rfl m 3).1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨A,B,hA,hB,hAB⟩ := uniform_gap_correction m
  refine ⟨A+8*C lo,B+8*L,by positivity,by positivity,?_⟩
  intro p q hp hq a b ha hb
  let K := cubicGapMass (![p,q] : Fin 2 → ℝ)
  have hK := cubicGapMass_bound (![p,q] : Fin 2 → ℝ)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hK
  have hS : p^2+q^2 ≤ 2 := by
    linarith [(sq_le_one_iff_abs_le_one p).2 hp, (sq_le_one_iff_abs_le_one q).2 hq]
  have hS0 : 0 ≤ p^2+q^2 := by positivity
  have hs : √(p^2+q^2) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  have hKcap : |K| ≤ 8 := by
    rw [abs_of_nonneg hK.1]
    calc
      _ ≤ 2 * (p^2+q^2) * √(p^2+q^2) := hK.2
      _ ≤ 2 * 2 * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) hs
          (Real.sqrt_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hCa := depthRemainder_compare hlo ha.1 (le_rfl : (0:ℝ) ≤ 0) m 3
  have haC : |C a| ≤ C lo := by rw [abs_of_nonneg hCa.1]; exact hCa.2.1
  obtain ⟨hma,hml⟩ := hAB hp hq ha hb
  have hcl : |C a - C b| ≤ L * |a-b| :=
    depthRemainder_depth_lipschitz m 3 hlo (le_rfl : (0:ℝ) ≤ 0) ha.1 hb.1
  constructor
  · change |gapCorrection m p q a - C a * K| ≤ _
    calc
      _ ≤ |gapCorrection m p q a| + |C a * K| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, mul_comm 8 (C lo)]
        exact add_le_add hma (mul_le_mul haC hKcap (abs_nonneg _) hC₀)
  · change |(gapCorrection m p q a - C a*K) - (gapCorrection m p q b - C b*K)| ≤ _
    rw [show (gapCorrection m p q a - C a*K) - (gapCorrection m p q b - C b*K) =
      (gapCorrection m p q a - gapCorrection m p q b) - (C a-C b)*K by ring]
    calc
      _ ≤ |gapCorrection m p q a - gapCorrection m p q b| + |(C a-C b)*K| := abs_sub _ _
      _ ≤ B*|a-b| + (L*|a-b|)*8 := by rw [abs_mul]; gcongr
      _ = _ := by ring

private noncomputable def cubicGapBalanceCorrection (k : ℕ) (p q l y : ℝ) : ℝ :=
  rescaledGapCorrection (cubicGapCorrection (k + 1)) k p q l y

/-- The cubic truncation keeps the pole exactly and applies the correction at the actual depth. -/
noncomputable def cubicGapBalance (k : ℕ) (p q l y : ℝ) : ℝ :=
  truncatedBalance k p q l y + gapNormalizer p q * cubicGapBalanceCorrection k p q l y

/-- The exact-pole cubic truncation eventually has one root in the rescaled band. -/
theorem eventually_unique_cubic_gap_root (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) :
    let c := limitScale k
    let f t := cubicGapBalance k (p t) (q t) (gapScale k (p t) (q t))
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ Ioo (c / 2) (3 * c / 2), f t y = 0 ∧
      ∀ z ∈ Icc (c / 2) (3 * c / 2), f t z = 0 → z = y := by
  exact eventually_unique_corrected_gap_root (cubicGapCorrection (k + 1))
    (uniform_cubic_gap_correction (k + 1)) k p q hq hpq

/-- Relative to the cubic truncation, the actual root has a signed fourth-order displacement. -/
theorem quartic_gap_root_displacement (k : ℕ) (p q z w : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ Ioo 0 (clusterDepth (q t) 1) ∧
      derivative (p t) (q t) k 1 (z t) = 0)
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      cubicGapBalance k (p t) (q t) (gapScale k (p t) (q t)) (w t) = 0) :
    let l t := gapScale k (p t) (q t)
    let N t := gapNormalizer (p t) (q t)
    let H t := (p t) ^ 4 + (p t) ^ 2 * (q t) ^ 2 + (q t) ^ 4
    Tendsto (fun t => (z t - l t * w t) / (l t * N t * H t)) (𝓝[>] 0)
      (𝓝 (limitScale k * (-depthRemainderMass (k + 1) 4 1) / (2 * ((k : ℝ) + 2)))) := by
  let c := limitScale k
  let l t := gapScale k (p t) (q t)
  let N t := gapNormalizer (p t) (q t)
  let H t := (p t) ^ 4 + (p t) ^ 2 * (q t) ^ 2 + (q t) ^ 4
  let y t := z t / l t
  let C := (-depthRemainderMass (k + 1) 4 1)
  let F t := cubicGapBalance k (p t) (q t) (l t)
  have hc : 0 < c := limitScale_pos k
  obtain ⟨e, he, hze⟩ := (hpq.and hz).exists
  have hk : Odd k := odd_of_eligible_root he.1 he.2 k hze.1 hze.2
  have hzPow := NymanVaryingEndpointThresholdScale.varying_threshold_scale k p q hq hpq hk z
    (by simpa only [clusterDepth, NymanThreeEndpointThresholdScale.derivative,
      NymanThreeEndpointThresholdScale.cluster, one_pow, one_mul] using hz)
  have hy : Tendsto y (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_of_nonneg_power k
    · filter_upwards [hpq, hz] with t ht hzt
      exact div_nonneg hzt.1.1.le (gapScale_pos k ht.1 ht.2).le
    · refine hzPow.congr' ?_
      filter_upwards [hpq] with t ht
      dsimp only [y, l]
      rw [div_pow, gapScale_pow k ht.1 ht.2, gapNormalizer]
  have hF : Tendsto (fun t => F t (y t) / (N t * H t)) (𝓝[>] 0)
      (𝓝 (c ^ (k + 2) * C)) := by
    refine ((hy.pow (k + 2)).mul (quartic_gap_balance_limit k p q z hq hpq hz)).congr' ?_
    filter_upwards [hpq, hz] with t ht hzt
    have hx : l t * y t = z t := mul_div_cancel₀ _ (gapScale_pos k ht.1 ht.2).ne'
    have hpow : y t ^ (k + 2) * N t = z t ^ (k + 2) := by
      have hlPow : l t ^ (k + 2) = N t := gapScale_pow k ht.1 ht.2
      rw [← hlPow, ← mul_pow, mul_comm, hx]
    have hpole : y t ^ (k + 2) *
        (N t * (scaledPole (p t) (q t) k (1, z t) / z t ^ (k + 2))) =
        scaledPole (p t) (q t) k (1, z t) := by
      rw [← mul_assoc, hpow, mul_div_cancel₀ _ (pow_ne_zero _ hzt.1.1.ne')]
    change y t ^ (k + 2) * ((_ - _) / (N t * H t)) = F t (y t) / (N t * H t)
    rw [← mul_div_assoc, mul_sub, hpole]
    unfold F cubicGapBalance truncatedBalance cubicGapBalanceCorrection rescaledGapCorrection
      cubicGapIntegral quadraticGapIntegral cubicGapCorrection
    rw [hx]
    congr 1
    ring
  have hquot := corrected_gap_displacement (cubicGapCorrection (k + 1))
    (uniform_cubic_gap_correction (k + 1)) k p q y w (fun t => N t * H t) (c ^ (k + 2) * C)
    hq hpq hy hw hF
  have hconst : c ^ (k + 2) * C / (2 * ((k : ℝ) + 2) * c ^ (k + 1)) =
      c * C / (2 * ((k : ℝ) + 2)) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    field_simp [hc.ne']
  rw [show limitScale k = c from rfl, hconst] at hquot
  refine hquot.congr' ?_
  filter_upwards [hpq] with t ht
  have hl0 : l t ≠ 0 := (gapScale_pos k ht.1 ht.2).ne'
  have hscale : l t * (y t - w t) = z t - l t * w t := by
    rw [mul_sub, mul_div_cancel₀ _ hl0]
  change (y t - w t) / (N t * H t) = _
  rw [← hscale, mul_assoc (l t), mul_div_mul_left _ _ hl0]

end D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanQuarticRootDisplacement
