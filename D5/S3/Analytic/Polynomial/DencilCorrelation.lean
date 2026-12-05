/- GID: D5/S3/Analytic/Polynomial/DencilCorrelation
   generality: P
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilCorrelation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The signed finite correlation and its radial beta expansion. -/

module

public import D5.S3.Analytic.Polynomial.DencilComplexBeta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Dencil's signed finite correlation

The coefficient pairs in [Sections 19–20.1](https://arxiv.org/html/2612.04540v1#S20.SS1)
give the imaginary part of the product of the angular derivative factor and the
conjugate of the nonconstant polynomial.
-/

open Finset Polynomial Complex MeasureTheory
open scoped BigOperators ComplexConjugate

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

@[expose] public noncomputable section

private theorem sum_range_pair {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M)
    (hdiag : ∀ i, f i i = 0) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, f i j) =
      ∑ i ∈ range n, ∑ j ∈ range i, (f i j + f j i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∑ i ∈ range (n + 1), ((∑ j ∈ range n, f i j) + f i n) :=
        sum_congr rfl fun i _ => sum_range_succ (f i) n
      _ = _ := by
        rw [sum_add_distrib, sum_range_succ (fun i => ∑ j ∈ range n, f i j),
          sum_range_succ (fun i => f i n), hdiag, add_zero, ih,
          sum_range_succ (fun i => ∑ j ∈ range i, (f i j + f j i)), sum_add_distrib]
        abel

private theorem sum_range_pair_by_lag {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range i, f i j) =
      ∑ k ∈ range (n - 1), ∑ j ∈ range (n - (k + 1)), f (j + (k + 1)) j := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.1 - x.2 - 1, x.2⟩)
    (fun x => ⟨x.2 + (x.1 + 1), x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    simp only [mem_sigma, mem_range] at hij ⊢
    omega
  · rintro ⟨k, j⟩ hkj
    simp only [mem_sigma, mem_range] at hkj ⊢
    omega
  · rintro ⟨i, j⟩ hij
    simp only [mem_sigma, mem_range] at hij
    have : j + (i - j - 1 + 1) = i := by omega
    simp [this]
  · rintro ⟨k, j⟩ _
    simp
  · rintro ⟨i, j⟩ hij
    simp only [mem_sigma, mem_range] at hij
    have : j + (i - j - 1 + 1) = i := by omega
    simp [this]

private theorem map_terminatingPolynomial_eq (α : ℝ) (n : ℕ) :
    (terminatingPolynomial α n).map Complex.ofRealHom =
      1 + ∑ j ∈ range n, monomial (j + 1) (coeff α n (j + 1) : ℂ) := by
  rw [terminatingPolynomial, sum_range_succ']
  simp only [Polynomial.map_add, Polynomial.map_sum, map_monomial, ofRealHom_eq_coe,
    show coeff α n 0 = 1 by simp [coeff], monomial_zero_left, C_1, Polynomial.map_one]
  exact add_comm _ _

private theorem exp_pair_im (θ : ℝ) (i j : ℕ) :
    let z := Complex.exp ((θ : ℂ) * I)
    (z ^ (i + 1) * conj (z ^ (j + 1))).im = Real.sin (((i : ℝ) - j) * θ) := by
  dsimp only
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj]
  simp only [map_mul, map_natCast, conj_ofReal, conj_I]
  rw [← Complex.exp_add, show ((i + 1 : ℕ) : ℂ) * ((θ : ℂ) * I) +
    ((j + 1 : ℕ) : ℂ) * ((θ : ℂ) * -I) = ((((i : ℝ) - j) * θ : ℝ) : ℂ) * I by
      push_cast
      ring, Complex.exp_ofReal_mul_I_im]

private theorem sin_mul_Q_eq_neg_im_exp (α θ : ℝ) (n : ℕ) :
    let z := Complex.exp ((θ : ℂ) * I)
    let F := (terminatingPolynomial α n).map Complex.ofRealHom - 1
    Real.sin θ * (Q α n).eval (Real.cos θ) = -(z * F.derivative.eval z * conj (F.eval z)).im := by
  dsimp only
  rw [map_terminatingPolynomial_eq, add_sub_cancel_left]
  let z := Complex.exp ((θ : ℂ) * I)
  let c := fun j => coeff α n (j + 1)
  change Real.sin θ * (Q α n).eval (Real.cos θ) =
    -(z * (derivative (∑ j ∈ range n, monomial (j + 1) (c j : ℂ))).eval z *
      conj ((∑ j ∈ range n, monomial (j + 1) (c j : ℂ)).eval z)).im
  have hprod :
      (z * (derivative (∑ j ∈ range n, monomial (j + 1) (c j : ℂ))).eval z *
        conj ((∑ j ∈ range n, monomial (j + 1) (c j : ℂ)).eval z)).im =
      ∑ i ∈ range n, ∑ j ∈ range n,
        ((i : ℝ) + 1) * c i * c j * Real.sin (((i : ℝ) - j) * θ) := by
    simp only [eval_finsetSum, derivative_monomial_succ, eval_monomial,
      map_sum, sum_mul, mul_sum, ← Complex.imCLM_apply]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [map_mul, conj_ofReal, Complex.imCLM_apply]
    rw [show z * ((c i : ℂ) * (↑i + 1) * z ^ i) *
        ((c j : ℂ) * conj (z ^ (j + 1))) =
        (((((i : ℝ) + 1) * c i * c j : ℝ) : ℂ)) * (z ^ (i + 1) * conj (z ^ (j + 1))) by
      push_cast
      rw [pow_succ]
      ring, Complex.im_ofReal_mul, exp_pair_im]
  rw [hprod, sum_range_pair _ (fun i => by simp), sum_range_pair_by_lag]
  simp only [Q, eval_finsetSum, eval_mul, eval_C, mul_sum, beta, mul_neg, ← mul_assoc,
    ← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  have hU : Real.sin (((k : ℝ) + 1) * θ) =
      (Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ := by
    exact_mod_cast (Chebyshev.U_real_cos (n := (k : ℤ)) (θ := θ)).symm
  push_cast
  rw [show ((j : ℝ) + ((k : ℝ) + 1) - j) * θ = ((k : ℝ) + 1) * θ by ring,
    show ((j : ℝ) - ((j : ℝ) + ((k : ℝ) + 1))) * θ = -(((k : ℝ) + 1) * θ) by ring,
    Real.sin_neg, hU]
  dsimp only [c]
  rw [show j + (k + 1) + 1 = j + 1 + (k + 1) by omega]
  ring

/-- The signed correlation on the unit circle, with the sine factor retained.
This identity holds for every real angle, including both endpoint angles. -/
theorem sin_mul_Q_eq_neg_im_correlation (α u : ℝ) (n : ℕ) :
    let z := -Complex.exp (-(u : ℂ) * I)
    let F := (terminatingPolynomial α n).map Complex.ofRealHom - 1
    Real.sin u * (Q α n).eval (-Real.cos u) = -(z * F.derivative.eval z * conj (F.eval z)).im := by
  have h := sin_mul_Q_eq_neg_im_exp α (Real.pi - u) n
  have hz : Complex.exp (((Real.pi - u : ℝ) : ℂ) * I) = -Complex.exp (-(u : ℂ) * I) := by
    rw [ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I,
      neg_mul, Complex.exp_neg, div_eq_mul_inv, neg_mul, one_mul]
  simpa only [hz, Real.sin_pi_sub, Real.cos_pi_sub] using h

/-- The divided correlation identity in Section 20.1 for interior angles. -/
theorem Q_eq_neg_im_correlation (α : ℝ) (n : ℕ) {u : ℝ}
    (hu : 0 < u) (huπ : u < Real.pi) :
    let z := -Complex.exp (-(u : ℂ) * I)
    let F := (terminatingPolynomial α n).map Complex.ofRealHom - 1
    (Q α n).eval (-Real.cos u) = -(z * F.derivative.eval z * conj (F.eval z)).im / Real.sin u := by
  dsimp only
  apply (eq_div_iff (Real.sin_pos_of_pos_of_lt_pi hu huπ).ne').mpr
  rw [mul_comm]
  exact sin_mul_Q_eq_neg_im_correlation α u n

private theorem continuousOn_weighted_intervalIntegral
    (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 1) (K : ℝ × ℝ → ℂ)
    (hK : ContinuousOn K (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    ContinuousOn (fun s : ℝ => ∫ y : ℝ in 0..1, (w y : ℂ) * K (s, y)) (Set.Icc 0 1) := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hwi : Integrable w μ := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hw
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hK.norm
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply MeasureTheory.continuousOn_of_dominated (bound := fun y => ‖w y‖ * M)
  · intro s hs
    have hKs : ContinuousOn (fun y => K (s, y)) (Set.Icc 0 1) :=
      hK.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hs, hy⟩)
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hwi.aestronglyMeasurable).mul
      (hKs.aestronglyMeasurable measurableSet_Icc)
  · intro s hs
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hM ⟨(s, y), ⟨hs, hy⟩, rfl⟩) (norm_nonneg _)
  · exact hwi.norm.mul_const M
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    exact continuousOn_const.mul
      (hK.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, hy⟩))

private theorem betaWeight_intervalIntegrable (v : ℝ) (hv : -1 < v) (m : ℕ) :
    IntervalIntegrable (fun y : ℝ => y ^ m * (1 - y) ^ v) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hv).comp_sub_left 1
  have h' : IntervalIntegrable (fun y : ℝ => (1 - y) ^ v) volume 0 1 := by
    simpa using h.symm
  exact h'.continuousOn_mul (continuous_id.pow m).continuousOn

private theorem one_add_real_mul_mem_slitPlane {r : ℂ} (hr : r.im ≠ 0) (s : ℝ) :
    1 + (s : ℂ) * r ∈ slitPlane := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  exact mem_slitPlane_iff.mpr (Or.inr (by simpa [mul_im] using mul_ne_zero hs hr))

private theorem continuousOn_radialBetaLeft (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (m : ℕ)
    {r : ℂ} (hr : r.im ≠ 0) :
    ContinuousOn (fun s : ℝ => complexBetaLeft t m ((s : ℂ) * r)) (Set.Icc 0 1) := by
  unfold complexBetaLeft
  apply continuousOn_weighted_intervalIntegral _
    (betaWeight_intervalIntegrable (-t) (by linarith) m)
    (fun p => ((p.2 : ℂ) + (p.1 : ℂ) * r) ^ (t : ℂ))
  intro p hp
  have hbase : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) + (p.1 : ℂ) * r) :=
    (continuous_ofReal.comp continuous_snd).add
      ((continuous_ofReal.comp continuous_fst).mul continuous_const)
  have hpoint : 0 ≤ ((p.2 : ℂ) + (p.1 : ℂ) * r).re ∨
      ((p.2 : ℂ) + (p.1 : ℂ) * r).im ≠ 0 := by
    rcases eq_or_ne p.1 0 with hs | hs
    · exact Or.inl (by simpa [hs] using hp.2.1)
    · exact Or.inr (by simpa [mul_im] using mul_ne_zero hs hr)
  have hpower := continuousAt_cpow_const_of_re_pos (w := (t : ℂ)) hpoint (by simpa using ht)
  exact (hpower.comp (x := p) hbase.continuousAt).continuousWithinAt

private theorem continuousOn_radialBetaRight (t : ℝ) (ht : -1 < t) (m : ℕ)
    {r : ℂ} (hr : r.im ≠ 0) :
    ContinuousOn (fun s : ℝ => complexBetaRight t m ((s : ℂ) * r)) (Set.Icc 0 1) := by
  unfold complexBetaRight
  apply continuousOn_weighted_intervalIntegral _ (betaWeight_intervalIntegrable t ht m)
    (fun p => (1 + (p.1 : ℂ) * r * (p.2 : ℂ)) ^ ((-t : ℝ) : ℂ))
  intro p _
  have hbase : Continuous (fun p : ℝ × ℝ => 1 + (p.1 : ℂ) * r * (p.2 : ℂ)) :=
    continuous_const.add (((continuous_ofReal.comp continuous_fst).mul continuous_const).mul
      (continuous_ofReal.comp continuous_snd))
  have hpoint : 1 + (p.1 : ℂ) * r * (p.2 : ℂ) ∈ slitPlane := by
    rw [mul_right_comm, ← ofReal_mul]
    exact one_add_real_mul_mem_slitPlane hr _
  have hpower := continuousAt_cpow_const (b := ((-t : ℝ) : ℂ)) hpoint
  exact (hpower.comp (x := p) hbase.continuousAt).continuousWithinAt

private theorem conj_mul_im_swap (a b : ℂ) : (a * conj b).im = -(b * conj a).im := by
  simp only [mul_im, conj_im, conj_re]
  ring

/-- The unnormalized radial expansion corresponding to equation (20.3).
The first term is the left-kernel contribution, the middle term pairs the
left and right contributions, and the last term pairs the right contributions. -/
theorem Q_eq_radialBetaCorrelation
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (m : ℕ) (hm : Odd m) {u : ℝ}
    (hu : 0 < u) (huπ : u < Real.pi) :
    let r := Complex.exp (-(u : ℂ) * I)
    let A : ℂ := (normalizer (1 + t) (m + 2) : ℝ)
    let C : ℂ := (normalizer (1 + t) (m + 2) * t * ((m : ℝ) + 1) /
      ((m : ℝ) + 1 + t) / realBetaIntegral (1 - t) ((m : ℝ) + 1 + t) : ℝ)
    let L := fun z : ℂ => (1 + z)⁻¹ * complexBetaLeft t m z
    let R := fun z : ℂ => (1 + z)⁻¹ *
      (z ^ (((m : ℝ) + 1 + t : ℝ) : ℂ) * complexBetaRight t m z)
    let B := fun w : ℝ → ℂ => A + r * C * (∫ s : ℝ in 0..1, w s * L ((s : ℂ) * r))
    let H := fun w : ℝ → ℂ => r * C * (∫ s : ℝ in 0..1, w s * R ((s : ℂ) * r))
    let w₁ : ℝ → ℂ := fun _ => 1
    let w₂ : ℝ → ℂ := fun s => 1 - (s : ℂ)
    (Q (1 + t) (m + 2)).eval (-Real.cos u) =
      (-(B w₁ * conj (B w₂)).im +
        (H w₁ * conj (B w₂) - H w₂ * conj (B w₁)).im -
        (H w₁ * conj (H w₂)).im) / Real.sin u := by
  dsimp only
  apply (eq_div_iff (Real.sin_pos_of_pos_of_lt_pi hu huπ).ne').mpr
  rw [mul_comm]
  set r := Complex.exp (-(u : ℂ) * I) with hr_def
  set A := Complex.ofReal (normalizer (1 + t) (m + 2))
  set C := Complex.ofReal (normalizer (1 + t) (m + 2) * t * ((m : ℝ) + 1) /
    ((m : ℝ) + 1 + t) / realBetaIntegral (1 - t) ((m : ℝ) + 1 + t))
  set L := fun z : ℂ => (1 + z)⁻¹ * complexBetaLeft t m z
  set R := fun z : ℂ => (1 + z)⁻¹ *
    (z ^ (((m : ℝ) + 1 + t : ℝ) : ℂ) * complexBetaRight t m z)
  set B := fun w : ℝ → ℂ => A + r * C * (∫ s : ℝ in 0..1, w s * L ((s : ℂ) * r))
  set H := fun w : ℝ → ℂ => r * C * (∫ s : ℝ in 0..1, w s * R ((s : ℂ) * r))
  let w₁ : ℝ → ℂ := fun _ => 1
  let w₂ : ℝ → ℂ := fun s => 1 - (s : ℂ)
  change _ = -(B w₁ * conj (B w₂)).im +
    (H w₁ * conj (B w₂) - H w₂ * conj (B w₁)).im - (H w₁ * conj (H w₂)).im
  have hrim : r.im ≠ 0 := by
    rw [hr_def, ← ofReal_neg, exp_ofReal_mul_I_im, Real.sin_neg, neg_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi hu huπ).ne'
  have hr : r ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hrim)
  have hunit : r * conj r = 1 := by
    rw [Complex.mul_conj, normSq_eq_norm_sq, hr_def, ← ofReal_neg, norm_exp_ofReal_mul_I]
    norm_num
  have harg : Continuous (fun s : ℝ => (s : ℂ) * r) := continuous_ofReal.mul continuous_const
  have hden : Continuous (fun s : ℝ => (1 + (s : ℂ) * r)⁻¹) :=
    (continuous_const.add harg).inv₀ fun s =>
      slitPlane_ne_zero (one_add_real_mul_mem_slitPlane hrim s)
  have hpow : Continuous (fun s : ℝ => ((s : ℂ) * r) ^ (((m : ℝ) + 1 + t : ℝ) : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hpoint : 0 ≤ ((s : ℂ) * r).re ∨ ((s : ℂ) * r).im ≠ 0 := by
      rcases eq_or_ne s 0 with rfl | hs
      · simp
      · exact Or.inr (by simpa [mul_im] using mul_ne_zero hs hrim)
    have hpos : 0 < (((m : ℝ) + 1 + t : ℝ) : ℂ).re := by
      simp only [ofReal_re]
      positivity
    exact (continuousAt_cpow_const_of_re_pos hpoint hpos).comp (x := s) harg.continuousAt
  have hL : ContinuousOn (fun s : ℝ => L ((s : ℂ) * r)) (Set.Icc 0 1) :=
    hden.continuousOn.mul (continuousOn_radialBetaLeft t ht ht₁ m hrim)
  have hR : ContinuousOn (fun s : ℝ => R ((s : ℂ) * r)) (Set.Icc 0 1) :=
    hden.continuousOn.mul
      (hpow.continuousOn.mul (continuousOn_radialBetaRight t (by linarith) m hrim))
  let K := fun z : ℂ => (1 + z)⁻¹ *
    (complexBetaLeft t m z - z ^ (((m : ℝ) + 1 + t : ℝ) : ℂ) * complexBetaRight t m z)
  have hsplit (w : ℝ → ℂ) (hw : Continuous w) :
      A + r * C * (∫ s : ℝ in 0..1, w s * K ((s : ℂ) * r)) = B w - H w := by
    have hK (s : ℝ) : K ((s : ℂ) * r) = L ((s : ℂ) * r) - R ((s : ℂ) * r) := by
      simp only [K, L, R, mul_sub]
    have hfun : (fun s : ℝ => w s * K ((s : ℂ) * r)) =
        fun s => w s * L ((s : ℂ) * r) - w s * R ((s : ℂ) * r) := by
      funext s
      rw [hK, mul_sub]
    have hLint : IntervalIntegrable (fun s => w s * L ((s : ℂ) * r)) volume 0 1 :=
      (hw.continuousOn.mul hL).intervalIntegrable_of_Icc zero_le_one
    have hRint : IntervalIntegrable (fun s => w s * R ((s : ℂ) * r)) volume 0 1 :=
      (hw.continuousOn.mul hR).intervalIntegrable_of_Icc zero_le_one
    rw [hfun, intervalIntegral.integral_sub hLint hRint]
    dsimp only [B, H]
    ring
  obtain ⟨hderiv, heval⟩ := eval_radial_eq_complexBetaSplit t ht ht₁ m hm hr
  let P := (terminatingPolynomial (1 + t) (m + 2)).map Complex.ofRealHom
  let F := P - 1
  have hFirst : -P.derivative.eval (-r) = B w₁ - H w₁ := by
    rw [← hsplit w₁ continuous_const]
    simpa only [w₁, one_mul] using hderiv
  have hSecond : F.eval (-r) = r * (B w₂ - H w₂) := by
    rw [← hsplit w₂ (continuous_const.sub continuous_ofReal)]
    change (P - 1).eval (-r) = _
    rw [eval_sub, eval_one]
    change P.eval (-r) = 1 + r * A + r ^ 2 * C *
      (∫ s : ℝ in 0..1, w₂ s * K ((s : ℂ) * r)) at heval
    rw [heval]
    ring
  have hFirst' : -r * F.derivative.eval (-r) = r * (B w₁ - H w₁) := by
    have hF : F.derivative = P.derivative := by simp [F]
    rw [hF, ← hFirst, neg_mul, mul_neg]
  change Real.sin u * _ = _
  have hCorr : Real.sin u * (Q (1 + t) (m + 2)).eval (-Real.cos u) =
      -(-r * F.derivative.eval (-r) * conj (F.eval (-r))).im :=
    sin_mul_Q_eq_neg_im_correlation (1 + t) u (m + 2)
  rw [hCorr, hFirst', hSecond, map_mul,
    show r * (B w₁ - H w₁) * (conj r * conj (B w₂ - H w₂)) =
      (r * conj r) * ((B w₁ - H w₁) * conj (B w₂ - H w₂)) by ring, hunit, one_mul]
  simp only [map_sub, sub_mul, mul_sub, sub_im, conj_mul_im_swap (B w₁) (H w₂)]
  ring

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
