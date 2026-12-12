/- GID: D5/S3/Analytic/Polynomial/DencilOscillatoryDisk
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Disk and Cauchy bounds for Dencil's complex oscillatory coefficients. -/

module

public import D5.S3.Analytic.Polynomial.DencilKernelError
import all D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothEndpoint
import all D5.S3.Analytic.Polynomial.DencilSmoothDisk
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Bounds on the radial beta moments control the removable quotients on the unit disk.
Cauchy's estimates then bound their derivatives on the first short arc.
-/

open Set Filter MeasureTheory intervalIntegral Complex
open scoped ComplexConjugate Topology

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

public noncomputable section

/-- The two right beta moments at the complex angle, with weights (1) and (1-s). -/
def complexBetaOscillatoryH (t : ℝ) (k : ℕ) (z : ℂ) : ℂ × ℂ :=
  let r := complexBetaAngle z
  (normalizedBetaHRadial t k r (fun _ => 1),
    normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ)))

/-- The cross coefficient continued by evaluating the conjugated factors at (-z). -/
def complexBetaOscillatoryK (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  let q := complexBetaAngle (-z)
  let H := complexBetaOscillatoryH t k z
  H.1 * (1 + (t : ℂ) * normalizedBetaGRadial t k q (fun s => 1 - (s : ℂ))) -
    H.2 * (1 + (t : ℂ) * normalizedBetaGRadial t k q (fun _ => 1))

/-- The removable quotient of the centered cross coefficient by `sin z`. -/
def complexBetaOscillatoryL (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  dslope (complexBetaOscillatoryK t k) 0 z / dslope Complex.sin 0 z

private def betaQuadraticNumerator (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ((complexBetaOscillatoryH t k z).1 * (complexBetaOscillatoryH t k (-z)).2 -
    (complexBetaOscillatoryH t k (-z)).1 * (complexBetaOscillatoryH t k z).2) / (2 * I)

/-- The removable imaginary-part quotient of the quadratic right beta term. -/
def complexBetaOscillatoryJ (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  dslope (betaQuadraticNumerator t k) 0 z / dslope Complex.sin 0 z

private theorem norm_normalizedBetaH_le_of_denominator {t : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) (k : ℕ) {r : ℂ} {B : ℝ} (hB : 0 < B) (hB₁ : B ≤ 1)
    (hden : ∀ y ∈ Icc (0 : ℝ) 1, B ≤ ‖1 + r * (y : ℂ)‖) :
    ‖normalizedBetaH t k r‖ ≤ 1 / B ^ 2 := by
  let w (y : ℝ) := y ^ k * (1 - y) ^ t
  let M := realBetaIntegral ((k : ℝ) + 1) (1 + t)
  have hM : 0 < M := by
    unfold M
    rw [realBetaIntegral_eq_gamma (by positivity) (by positivity)]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity))) (Real.Gamma_pos_of_pos (by positivity))
  have hmass : (∫ y : ℝ in 0..1, w y) = M := by
    simp [w, M, realBetaIntegral, Real.rpow_natCast, add_comm 1 t]
  have hw : Continuous w :=
    (continuous_id.pow k).mul ((Real.continuous_rpow_const ht.le).comp
      (continuous_const.sub continuous_id))
  have hI : ‖complexBetaRight t k r‖ ≤ M * (1 / B) := by
    unfold complexBetaRight
    rw [← hmass, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
      ((hw.mul continuous_const).intervalIntegrable 0 1)
    apply Filter.Eventually.of_forall
    intro y hy
    have hw₀ : 0 ≤ w y :=
      mul_nonneg (pow_nonneg hy.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _)
    change ‖(w y : ℂ) * (1 + r * (y : ℂ)) ^ ((-t : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, norm_real, Real.norm_of_nonneg hw₀, norm_cpow_real]
    apply mul_le_mul_of_nonneg_left _ hw₀
    calc
      _ ≤ B ^ (-t) := Real.rpow_le_rpow_of_nonpos hB (hden y ⟨hy.1.le, hy.2⟩) (by linarith)
      _ ≤ B ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hB hB₁ (by linarith)
      _ = 1 / B := by rw [Real.rpow_neg_one, one_div]
  have hb : B ≤ ‖1 + r‖ := by simpa using hden 1 ⟨zero_le_one, le_rfl⟩
  have hd : 0 ≤ betaD t k := by unfold betaD; positivity
  have hd₁ := (beta_normalizer_bounds t ht ht₁ k).2.1.le
  unfold normalizedBetaH
  change ‖(betaD t k : ℂ) * (1 + r)⁻¹ * (complexBetaRight t k r / (M : ℂ))‖ ≤ _
  rw [norm_mul, norm_mul, norm_inv, norm_div, norm_real, norm_real,
    Real.norm_of_nonneg hd, Real.norm_of_nonneg hM.le]
  calc
    _ ≤ 1 * B⁻¹ * ((M * (1 / B)) / M) := by
      gcongr
    _ = _ := by field_simp

private theorem norm_normalizedBetaH_le_one {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (k : ℕ) {r : ℂ} (hr : 0 ≤ r.re) : ‖normalizedBetaH t k r‖ ≤ 1 := by
  simpa using norm_normalizedBetaH_le_of_denominator ht ht₁ k zero_lt_one le_rfl
    (r := r) (fun y hy => by
      have h := re_le_norm (1 + r * (y : ℂ))
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at h
      exact (le_add_of_nonneg_right (mul_nonneg hr hy.1)).trans h)

private theorem norm_betaHRadial_le {t : ℝ} (ht : 0 < t) (k : ℕ) {r : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hh : ∀ s ∈ Icc (0 : ℝ) 1, ‖normalizedBetaH t k ((s : ℂ) * r)‖ ≤ B) :
    ‖normalizedBetaHRadial t k r (fun _ => 1)‖ ≤ B ∧
    ‖normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ))‖ ≤ B / ((k : ℝ) + 2) := by
  let n : ℝ := (k : ℝ) + 2
  let p : ℝ := (k : ℝ) + 1 + t
  have hn : 0 < n := by unfold n; positivity
  have hp : 0 ≤ p := by unfold p; positivity
  have hnp : n ≤ p + 1 := by dsimp [n, p]; linarith
  have hI : (∫ s : ℝ in 0..1, s ^ p) = 1 / (p + 1) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < p)),
      Real.zero_rpow (by dsimp [p]; positivity : p + 1 ≠ 0), Real.one_rpow, sub_zero]
  have hW : (∫ s : ℝ in 0..1, (1 - s) * s ^ p) = 1 / (p + 1) - 1 / (p + 2) := by
    simp_rw [sub_mul, one_mul]
    have heq (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : s ^ p - s * s ^ p = s ^ p - s ^ (p + 1) := by
      rw [Real.rpow_add_one hs.1.ne', mul_comm s]
    rw [integral_congr_Ioo_of_le zero_le_one heq, intervalIntegral.integral_sub
      ((Real.continuous_rpow_const hp).intervalIntegrable 0 1)
      ((Real.continuous_rpow_const (by positivity : 0 ≤ p + 1)).intervalIntegrable 0 1), hI,
      integral_rpow (Or.inl (by linarith : -1 < p + 1)),
      Real.zero_rpow (by positivity : p + 1 + 1 ≠ 0), Real.one_rpow, sub_zero]
    ring
  have hBound {w : ℝ → ℝ} (hw : Continuous w) (hw₀ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ w s) :
      ‖normalizedBetaHRadial t k r (fun s => (w s : ℂ))‖ ≤
        n * ((∫ s : ℝ in 0..1, w s * s ^ p) * B) := by
    have h := norm_radial_moment_le (r := r) (w := fun s => w s * s ^ p)
      (B := fun _ => B) (hw.mul (Real.continuous_rpow_const hp)) continuous_const
      (fun s hs => mul_nonneg (hw₀ s hs) (Real.rpow_nonneg hs.1 _)) hh
    rw [intervalIntegral.integral_mul_const] at h
    have hC : ((k : ℂ) + 2) = (n : ℂ) := by simp [n]
    simpa only [normalizedBetaHRadial, p, hC, betaRadialMoment, ofReal_mul, norm_mul,
      norm_real, Real.norm_of_nonneg hn.le] using mul_le_mul_of_nonneg_left h hn.le
  constructor
  · have h := hBound (w := fun _ => 1) continuous_const (by simp)
    simp only [ofReal_one, one_mul, hI] at h
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hB (by
      simpa [div_eq_mul_inv] using (div_le_one (by positivity : 0 < p + 1)).mpr hnp)
  · have h := hBound (w := fun s => 1 - s) (continuous_const.sub continuous_id)
      (fun s hs => sub_nonneg.mpr hs.2)
    simp only [ofReal_sub, ofReal_one, hW] at h
    refine h.trans ?_
    have heq : n * ((1 / (p + 1) - 1 / (p + 2)) * B) =
        (n / (p + 1)) * (B / (p + 2)) := by
      field_simp
      ring
    rw [heq]
    exact (mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr hnp)).trans
      (div_le_div_of_nonneg_left hB hn (by linarith))

private theorem norm_betaGRadial_le {t : ℝ} {k : ℕ} {r : ℂ} {B : ℝ}
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, ‖normalizedBetaG t k ((s : ℂ) * r)‖ ≤ B) :
    ‖normalizedBetaGRadial t k r (fun _ => 1)‖ ≤ ‖r‖ * B ∧
    ‖normalizedBetaGRadial t k r (fun s => 1 - (s : ℂ))‖ ≤ ‖r‖ * (B / 2) := by
  have h₁ := norm_radial_moment_le (w := fun _ => 1) (B := fun _ => B)
    continuous_const continuous_const (by simp) hg
  have h₂ := norm_radial_moment_le (w := fun s => 1 - s) (B := fun _ => B)
    (continuous_const.sub continuous_id) continuous_const (fun s hs => sub_nonneg.mpr hs.2) hg
  rw [intervalIntegral.integral_mul_const, integral_one_sub_unit] at h₂
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, one_smul] at h₁
  simp only [ofReal_sub, ofReal_one] at h₂
  simp only [normalizedBetaGRadial, norm_mul]
  exact ⟨mul_le_mul_of_nonneg_left (by simpa [betaRadialMoment] using h₁) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (h₂.trans_eq (by ring)) (norm_nonneg _)⟩

private theorem norm_betaOscillatory_coefficients {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} {z : ℂ} {B G R : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hR : ‖complexBetaAngle (-z)‖ ≤ R)
    (hh : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖normalizedBetaH t k ((s : ℂ) * complexBetaAngle z)‖ ≤ B)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖normalizedBetaG t k ((s : ℂ) * complexBetaAngle (-z))‖ ≤ G) :
    ‖(complexBetaOscillatoryH t k z).1‖ ≤ B ∧
    ‖(complexBetaOscillatoryH t k z).2‖ ≤ B / ((k : ℝ) + 2) ∧
    ‖complexBetaOscillatoryK t k z‖ ≤
      B * (1 + R * (G / 2)) + B / ((k : ℝ) + 2) * (1 + R * G) := by
  have hH := norm_betaHRadial_le ht k hB hh
  have hG' := norm_betaGRadial_le hg
  have hScale (w : ℂ) {A : ℝ} (h : ‖w‖ ≤ A) : ‖1 + (t : ℂ) * w‖ ≤ 1 + A := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    exact add_le_add_right ((mul_le_of_le_one_left (norm_nonneg _) ht₁.le).trans h) 1
  have hb := hScale _ (hG'.2.trans (mul_le_mul_of_nonneg_right hR (by positivity)))
  have hy := hScale _ (hG'.1.trans (mul_le_mul_of_nonneg_right hR hG))
  refine ⟨hH.1, hH.2, (norm_sub_le _ _).trans ?_⟩
  simp only [norm_mul]
  exact add_le_add (mul_le_mul hH.1 hb (norm_nonneg _) hB)
    (mul_le_mul hH.2 hy (norm_nonneg _) (by positivity))

/-- The bounds on the two right moments and the cross coefficient on the closed unit disk. -/
private theorem norm_complexBetaOscillatoryCoefficients_disk {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(complexBetaOscillatoryH t k z).1‖ ≤ 1 ∧
    ‖(complexBetaOscillatoryH t k z).2‖ ≤ 1 / ((k : ℝ) + 2) ∧
    ‖complexBetaOscillatoryK t k z‖ < 49 / 20 := by
  have hz' : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  have hπ : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hr := re_complexBetaAngle_pos (hz.trans_lt hπ)
  have hq := re_complexBetaAngle_pos (hz'.trans_lt hπ)
  have hk₀ : 0 < k := by omega
  have hkR : (59 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (1 - t) / (k : ℝ) ≤ 1 / 59 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := norm_betaOscillatory_coefficients ht ht₁ (k := k) (z := z) (B := 1)
    (G := 60 / 59) (R := 68 / 25) zero_le_one (by norm_num)
    (by
      rw [complexBetaAngle, norm_exp]
      simp only [mul_re, I_re, mul_zero, I_im, mul_one, zero_sub, neg_neg]
      have h := (Real.exp_le_exp.mpr ((im_le_norm (-z)).trans hz')).trans Real.exp_one_lt_d9.le
      simpa only [neg_im] using h.trans (by norm_num : (2.7182818286 : ℝ) ≤ 68 / 25))
    (fun s hs => norm_normalizedBetaH_le_one ht ht₁ k (radial_re_nonneg hr.le hs.1))
    (fun s hs => (norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀
      (radial_re_nonneg hq.le hs.1)).trans (by linarith))
  refine ⟨h.1, h.2.1, h.2.2.trans_lt ?_⟩
  have hInv : 1 / ((k : ℝ) + 2) ≤ 1 / 61 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  linarith

private theorem differentiableAt_normalizedBetaH {t : ℝ} (ht : 0 < t) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (normalizedBetaH t k) z := by
  unfold normalizedBetaH
  have hden : 1 + z ≠ 0 := slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl (by simp; linarith)))
  have hInv : DifferentiableAt ℂ (fun v : ℂ => (1 + v)⁻¹) z :=
    (differentiableAt_id.const_add 1).inv hden
  have h := hasDerivAt_complexBetaRight t (by linarith) k (mem_slitPlane_iff.mpr (.inl hz))
  exact (hInv.const_mul _).mul (h.differentiableAt.div_const _)

private theorem differentiableAt_betaHRadial_angle {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (k : ℕ) {w : ℝ → ℂ} (hw : Continuous w) {z : ℂ} (hz : ‖z‖ < Real.pi / 2) :
    DifferentiableAt ℂ (fun v => normalizedBetaHRadial t k (complexBetaAngle v) w) z := by
  let p : ℝ := (k : ℝ) + 1 + t
  have hw' : Continuous (fun s : ℝ => w s * (s ^ p : ℝ)) :=
    hw.mul (continuous_ofReal.comp (Real.continuous_rpow_const (by unfold p; positivity)))
  have h := (radial_moment_hasDerivAt (fun _ hp => differentiableAt_normalizedBetaH ht k hp)
    (fun _ hp => norm_normalizedBetaH_le_one ht ht₁ k hp.le) hw' (re_complexBetaAngle_pos hz)).2
  exact (h.differentiableAt.comp z (by unfold complexBetaAngle; fun_prop)).const_mul _

private theorem differentiableAt_betaGRadial_angle {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) {w : ℝ → ℂ} (hw : Continuous w) {z : ℂ}
    (hz : ‖z‖ < Real.pi / 2) :
    DifferentiableAt ℂ (fun v => normalizedBetaGRadial t k (complexBetaAngle v) w) z := by
  have hA : DifferentiableAt ℂ complexBetaAngle z := by unfold complexBetaAngle; fun_prop
  have h := (radial_moment_hasDerivAt (fun _ hp => differentiableAt_normalizedBetaG ht₁ k hp)
    (fun _ hp => norm_normalizedBetaG_le_one_add_eps ht ht₁ hk hp.le) hw
    (re_complexBetaAngle_pos hz)).2
  exact hA.mul (h.differentiableAt.comp z hA)

private theorem differentiableOn_betaOscillatoryK {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) :
    DifferentiableOn ℂ (complexBetaOscillatoryK t k) (Metric.ball 0 (Real.pi / 2)) := by
  intro z hz
  have hz' : ‖z‖ < Real.pi / 2 := by simpa [Metric.mem_ball] using hz
  have hzNeg : ‖-z‖ < Real.pi / 2 := by rwa [norm_neg]
  have hneg : DifferentiableAt ℂ (fun v : ℂ => -v) z := differentiableAt_id.neg
  have hw₁ : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
  have hw₂ : Continuous (fun s : ℝ => 1 - (s : ℂ)) := continuous_const.sub continuous_ofReal
  have hH₁ := differentiableAt_betaHRadial_angle ht ht₁ k hw₁ hz'
  have hH₂ := differentiableAt_betaHRadial_angle ht ht₁ k hw₂ hz'
  have hb := ((differentiableAt_betaGRadial_angle ht ht₁ hk hw₂ hzNeg).comp z hneg)
  have hy := ((differentiableAt_betaGRadial_angle ht ht₁ hk hw₁ hzNeg).comp z hneg)
  exact ((hH₁.mul ((hb.const_mul (t : ℂ)).const_add 1)).sub
    (hH₂.mul ((hy.const_mul (t : ℂ)).const_add 1))).differentiableWithinAt

private theorem differentiableOn_betaQuadraticNumerator {t : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) (k : ℕ) :
    DifferentiableOn ℂ (betaQuadraticNumerator t k) (Metric.ball 0 (Real.pi / 2)) := by
  intro z hz
  have hz' : ‖z‖ < Real.pi / 2 := by simpa [Metric.mem_ball] using hz
  have hzNeg : ‖-z‖ < Real.pi / 2 := by rwa [norm_neg]
  have hneg : DifferentiableAt ℂ (fun v : ℂ => -v) z := differentiableAt_id.neg
  have hw₁ : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
  have hw₂ : Continuous (fun s : ℝ => 1 - (s : ℂ)) := continuous_const.sub continuous_ofReal
  have h₁ := differentiableAt_betaHRadial_angle ht ht₁ k hw₁ hz'
  have h₂ := differentiableAt_betaHRadial_angle ht ht₁ k hw₂ hz'
  have h₁neg := (differentiableAt_betaHRadial_angle ht ht₁ k hw₁ hzNeg).comp z hneg
  have h₂neg := (differentiableAt_betaHRadial_angle ht ht₁ k hw₂ hzNeg).comp z hneg
  exact (((h₁.mul h₂neg).sub (h₁neg.mul h₂)).div_const (2 * I)).differentiableWithinAt

private theorem betaOscillatoryJ_eq_quotient (t : ℝ) (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    complexBetaOscillatoryJ t k z = betaQuadraticNumerator t k z / Complex.sin z := by
  unfold complexBetaOscillatoryJ
  rw [dslope_div_sin_eq_quotient _ hz]
  simp [betaQuadraticNumerator, neg_zero]

private theorem norm_le_on_closedUnitDisk {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 (Real.pi / 2)))
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ C := by
  have hπ : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hd := hf.mono (Metric.closedBall_subset_ball (x := (0 : ℂ)) hπ)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hd.diffContOnCl_ball subset_rfl) (C := C) (fun w hw => hC w ?_) ?_
  · simpa [Metric.mem_sphere] using Metric.frontier_ball_subset_sphere hw
  · rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_closedBall, dist_zero_right]
    exact hz

private theorem norm_betaQuadraticNumerator_le {t : ℝ} {k : ℕ} {z : ℂ} {B : ℝ}
    (hB : 0 ≤ B)
    (h₁ : ‖(complexBetaOscillatoryH t k z).1‖ ≤ B)
    (h₂ : ‖(complexBetaOscillatoryH t k z).2‖ ≤ B / ((k : ℝ) + 2))
    (h₁' : ‖(complexBetaOscillatoryH t k (-z)).1‖ ≤ B)
    (h₂' : ‖(complexBetaOscillatoryH t k (-z)).2‖ ≤ B / ((k : ℝ) + 2)) :
    ‖betaQuadraticNumerator t k z‖ ≤ B ^ 2 / ((k : ℝ) + 2) := by
  unfold betaQuadraticNumerator
  rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ (B * (B / ((k : ℝ) + 2)) + B * (B / ((k : ℝ) + 2))) / 2 := by gcongr
    _ = _ := by ring

private theorem norm_oscillatoryL_zero_le {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) : ‖complexBetaOscillatoryL t k 0‖ ≤ 49 / 20 := by
  rw [complexBetaOscillatoryL, dslope_same, dslope_same]
  simp only [Complex.deriv_sin, Complex.cos_zero, div_one]
  have hc := (differentiableOn_betaOscillatoryK ht ht₁ (by omega : 0 < k)).mono
    (Metric.closedBall_subset_ball (x := (0 : ℂ)) (show 1 < Real.pi / 2 by
      linarith [Real.pi_gt_three]))
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := 1) (by norm_num)
    (hc.diffContOnCl_ball subset_rfl) (fun w hw =>
      (norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk (z := w)
        (by simpa [dist_zero_right] using (Metric.mem_sphere.mp hw).le)).2.2.le)
  simpa using h

private theorem oscillatoryQuotients_disk_bounds {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖complexBetaOscillatoryL t k z‖ < 6 ∧
    ‖complexBetaOscillatoryJ t k z‖ ≤ (5 / 4) / ((k : ℝ) + 2) := by
  have hk₀ : 0 < k := by omega
  have hL := differentiableOn_dslope_div_sin (differentiableOn_betaOscillatoryK ht ht₁ hk₀)
  have hJ := differentiableOn_dslope_div_sin (differentiableOn_betaQuadraticNumerator ht ht₁ k)
  have hK₀ := (norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk (z := 0) (by simp)).2.2
  have hne (w : ℂ) (hw : ‖w‖ = 1) : w ≠ 0 := by
    rintro rfl
    simp at hw
  constructor
  · refine (norm_le_on_closedUnitDisk hL (C := 245 / 41) (fun w hw => ?_) hz).trans_lt (by norm_num)
    change ‖complexBetaOscillatoryL t k w‖ ≤ _
    rw [complexBetaOscillatoryL, dslope_div_sin_eq_quotient _ (hne w hw), norm_div]
    have hs := norm_sin_ge_on_unit_sphere hw
    apply (div_le_iff₀ (by linarith)).mpr
    have hK := (norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk hw.le).2.2
    exact (norm_sub_le _ _).trans (by linarith)
  · apply norm_le_on_closedUnitDisk hJ (fun w hw => ?_) hz
    change ‖complexBetaOscillatoryJ t k w‖ ≤ _
    rw [betaOscillatoryJ_eq_quotient t k (hne w hw), norm_div]
    have hs := norm_sin_ge_on_unit_sphere hw
    have hH := norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk hw.le
    have hH' := norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk (z := -w)
      (by rw [norm_neg, hw])
    apply (div_le_iff₀ (by linarith)).mpr
    have hN := norm_betaQuadraticNumerator_le zero_le_one hH.1 hH.2.1 hH'.1 hH'.2.1
    refine hN.trans ?_
    have hn : 0 < (k : ℝ) + 2 := by positivity
    field_simp
    linarith

private theorem oscillatory_derivative_bounds {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) (hu : 0 ≤ u) (hu' : u ≤ 4 / ((k : ℝ) + 2 + t)) :
    ‖deriv (complexBetaOscillatoryL t k) (u : ℂ)‖ ≤ 8 ∧
    ‖iteratedDeriv 2 (complexBetaOscillatoryL t k) (u : ℂ)‖ ≤ 22 ∧
    ‖iteratedDeriv 2 (complexBetaOscillatoryJ t k) (u : ℂ)‖ ≤ 10 / ((k : ℝ) + 2) := by
  have hkR : (59 : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall : u < 1 / 4 := hu'.trans_lt (by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith)
  have hball : Metric.closedBall (u : ℂ) (3 / 4) ⊆ Metric.ball 0 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right]
    have h := norm_add_le (w - (u : ℂ)) (u : ℂ)
    rw [sub_add_cancel, norm_real, Real.norm_of_nonneg hu] at h
    linarith
  have hπ : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsub := hball.trans (Metric.ball_subset_ball hπ.le)
  have hL := differentiableOn_dslope_div_sin
    (differentiableOn_betaOscillatoryK ht ht₁ (show 0 < k by omega))
  have hJ := differentiableOn_dslope_div_sin (differentiableOn_betaQuadraticNumerator ht ht₁ k)
  have hC (w : ℂ) (hw : w ∈ Metric.sphere (u : ℂ) (3 / 4)) :=
    oscillatoryQuotients_disk_bounds ht ht₁ hk (z := w)
      (le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using
        (hball (Metric.sphere_subset_closedBall hw))))
  have h₁ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : 0 < (3 / 4 : ℝ)) ((hL.mono hsub).diffContOnCl_ball subset_rfl)
    (fun w hw => (hC w hw).1.le)
  have h₂ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by norm_num : 0 < (3 / 4 : ℝ)) ((hL.mono hsub).diffContOnCl_ball subset_rfl)
    (fun w hw => (hC w hw).1.le)
  have h₃ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by norm_num : 0 < (3 / 4 : ℝ)) ((hJ.mono hsub).diffContOnCl_ball subset_rfl)
    (fun w hw => (hC w hw).2)
  norm_num at h₁ h₂
  refine ⟨h₁, h₂.trans (by norm_num), h₃.trans ?_⟩
  have hn : 0 < (k : ℝ) + 2 := by positivity
  field_simp
  norm_num

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
