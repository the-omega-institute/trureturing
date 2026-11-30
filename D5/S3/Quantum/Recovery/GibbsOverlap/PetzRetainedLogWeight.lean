/- GID: D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp retained log-derivative bound for ordinary Petz recovery. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Analytic.PetzLogisticEvaluation
import D5.S3.Quantum.Divergence.UmegakiRareFlagBKM
import D5.S3.Quantum.Information.ComplementaryCorrelations.AnchorMeasurementBKM
import D5.S3.Quantum.Measurement.DetectorSensorDickeOptimality
import D5.S3.Quantum.Recovery.GibbsOverlap.MarginalMatchedGibbs
import D5.S3.Weil.ZetaLinear.RankTrace

/-!
# Retained reference log weight for ordinary Petz recovery

The normalized divided-difference kernel acts by Schur multiplication on the
inverse-square-root congruence of a positive rare block. Its rank-one lower
bound therefore gives an ambient matrix inequality and the rare mass estimate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

open PetzExponentialBoundaryEvaluation (distinctFrequencies petzWeight petzWeight_pos
  continuous_petzWeight)
open ExponentialGramWeightedEvaluation (exponentialSum)
open D5.S3.Divergence.LogDerivTrace (logDeriv)
open D5.S3.Quantum.Divergence.UmegakiRareFlagBKM (pair_kernel_eval)
open D5.S3.Quantum.Matrix.SpectralPower (mpow)
open D5.S3.Quantum.Recovery.GibbsOverlap.MarginalMatchedGibbs
  (MatchingData rareRecovery physical_rare_flag_weights referenceState gibbsState)
open D5.S3.Quantum.Recovery.BKMFlagRefinement (partialTracePetz)
open D5.S3.Quantum.Information.PartialTraceMutualInformation
  (partialTraceLeft partialTraceRight)

open private inverseMean from
  D5.S3.Quantum.Information.ComplementaryCorrelations.AnchorMeasurementBKM

open private trace_rare_recovery from
  D5.S3.Quantum.Recovery.GibbsOverlap.MarginalMatchedGibbs

open private integral_petzWeight_mul_cos from D5.S3.Analytic.PetzStripFiniteSeries
open private mode integral_weighted_mode weighted_energy_eq_gram from
  D5.S3.Analytic.PetzLogisticEvaluation
open private exponentialSum_eq_zero_of_real coefficients_eq_zero star_dotProduct_ones from
  D5.S3.Analytic.ExponentialGramWeightedEvaluation

namespace D5.S3.Quantum.Recovery.PetzRetainedLogWeight

private def logDivDiff (a b : ℝ) : ℝ :=
  if a = b then 1 / a else (Real.log a - Real.log b) / (a - b)

/-- The matrix of normalized log divided differences at positive reference values. -/
private def logGram {ι : Type*} (q : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ((Real.sqrt (q i) * Real.sqrt (q j) * logDivDiff (q i) (q j) : ℝ) : ℂ)

private theorem logGram_diag {ι : Type*} (q : ι → ℝ) (hq : ∀ i, 0 < q i) (i : ι) :
    logGram q i i = 1 := by
  have hs : Real.sqrt (q i) * Real.sqrt (q i) = q i := Real.mul_self_sqrt (hq i).le
  simp [logGram, logDivDiff, hs, div_eq_mul_inv, (hq i).ne']

private theorem logGram_hermitian {ι : Type*} (q : ι → ℝ) :
    (logGram q).IsHermitian := by
  change (logGram q)ᴴ = logGram q
  ext i j : 1
  have hsymm (a b : ℝ) : logDivDiff b a = logDivDiff a b := by
    by_cases h : a = b
    · subst b
      rfl
    · simp only [logDivDiff, h, Ne.symm h, ite_false]
      rw [show Real.log b - Real.log a = -(Real.log a - Real.log b) by ring,
        show b - a = -(a - b) by ring, neg_div_neg_eq]
  simp only [Matrix.conjTranspose_apply, logGram, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal, hsymm (q i) (q j)]
  rw [mul_comm (Real.sqrt (q j)) (Real.sqrt (q i))]

private theorem two_sqrt_mul_sinh_log_sub (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * (Real.sqrt a * Real.sqrt b) * Real.sinh ((Real.log b - Real.log a) / 2) =
      b - a := by
  let x := (Real.log b - Real.log a) / 2
  have hsA : Real.exp (Real.log a / 2) = Real.sqrt a := by
    rw [Real.exp_half, Real.exp_log ha]
  have hsB : Real.exp (Real.log b / 2) = Real.sqrt b := by
    rw [Real.exp_half, Real.exp_log hb]
  have hplus : Real.sqrt a * Real.sqrt b * Real.exp x = b := by
    rw [← hsA, ← hsB, ← Real.exp_add, ← Real.exp_add,
      show Real.log a / 2 + Real.log b / 2 + x = Real.log b by dsimp [x]; ring,
      Real.exp_log hb]
  have hminus : Real.sqrt a * Real.sqrt b * Real.exp (-x) = a := by
    rw [← hsA, ← hsB, ← Real.exp_add, ← Real.exp_add,
      show Real.log a / 2 + Real.log b / 2 + -x = Real.log a by dsimp [x]; ring,
      Real.exp_log ha]
  change 2 * (Real.sqrt a * Real.sqrt b) * Real.sinh x = b - a
  rw [Real.sinh_eq]
  linear_combination hplus - hminus

private theorem correlation_sq_eq_logGram {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) (i j : ι) :
    (‖PetzLogisticEvaluation.correlation (fun k => Real.log (q k)) i j‖ ^ 2 : ℂ) =
      logGram q i j := by
  let ω : ι → ℝ := fun k => Real.log (q k)
  have h := (PetzLogisticEvaluation.exact_gram_factorization ω).2.2 i j
  change (∫ t : ℝ, (petzWeight t : ℂ) * mode (ω j - ω i) t) = _ at h
  rw [integral_weighted_mode, integral_petzWeight_mul_cos] at h
  rw [← h]
  change ((if Real.log (q j) - Real.log (q i) = 0 then 1 else
    ((Real.log (q j) - Real.log (q i)) / 2) /
      Real.sinh ((Real.log (q j) - Real.log (q i)) / 2) : ℝ) : ℂ) = _
  by_cases he : q i = q j
  · rw [show Real.log (q j) - Real.log (q i) = 0 by rw [he, sub_self], ite_eq_left rfl]
    change (1 : ℂ) = logGram q i j
    simpa [logGram, logDivDiff, he] using (logGram_diag q hq j).symm
  · have hd : Real.log (q j) - Real.log (q i) ≠ 0 :=
      sub_ne_zero.mpr fun hl => he (Real.log_injOn_pos (hq i) (hq j) hl.symm)
    have hs : Real.sinh ((Real.log (q j) - Real.log (q i)) / 2) ≠ 0 :=
      Real.sinh_ne_zero.mpr (div_ne_zero hd (by norm_num))
    rw [ite_eq_right hd]
    change Complex.ofReal _ = Complex.ofReal (_ * logDivDiff (q i) (q j))
    apply congrArg Complex.ofReal
    rw [logDivDiff, ite_eq_right he, ← mul_div_assoc, div_eq_div_iff hs (sub_ne_zero.mpr he)]
    linear_combination ((Real.log (q j) - Real.log (q i)) / 2) *
      two_sqrt_mul_sinh_log_sub (q i) (q j) (hq i) (hq j)

private theorem logGram_energy {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) (x : ι → ℂ) :
    let ω := fun i => Real.log (q i)
    let f := fun t : ℝ => petzWeight t * ‖exponentialSum ω x (t : ℂ)‖ ^ 2
    Integrable f ∧ star x ⬝ᵥ (logGram q *ᵥ x) = Complex.ofReal (∫ t : ℝ, f t) := by
  obtain ⟨hi, h⟩ := weighted_energy_eq_gram (fun i => Real.log (q i)) x
  simp_rw [correlation_sq_eq_logGram q hq] at h
  refine ⟨hi, ?_⟩
  rw [h]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem logGram_posDef {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) (hinj : Function.Injective q) :
    (logGram q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (logGram_hermitian q) fun x hx => ?_
  let ω : ι → ℝ := fun i => Real.log (q i)
  let f : ℝ → ℝ := fun t => petzWeight t * ‖exponentialSum ω x (t : ℂ)‖ ^ 2
  have hω : Function.Injective ω := fun i j hij =>
    hinj (Real.log_injOn_pos (hq i) (hq j) hij)
  obtain ⟨hi, hf⟩ := logGram_energy q hq x
  change Integrable f at hi
  change star x ⬝ᵥ (logGram q *ᵥ x) = Complex.ofReal (∫ t, f t) at hf
  have hnz : ∃ t : ℝ, exponentialSum ω x (t : ℂ) ≠ 0 := by
    by_contra h
    have hz (t : ℝ) : exponentialSum ω x (t : ℂ) = 0 := by
      by_contra ht
      exact h ⟨t, ht⟩
    exact hx (coefficients_eq_zero ω x hω (exponentialSum_eq_zero_of_real ω x fun t _ => hz t))
  obtain ⟨t, ht⟩ := hnz
  have hc : Continuous f := continuous_petzWeight.mul (by unfold exponentialSum; fun_prop)
  have hn : 0 ≤ f := fun s => mul_nonneg (petzWeight_pos s).le (sq_nonneg _)
  have hp : 0 < ∫ s, f s := integral_pos_of_integrable_nonneg_nonzero hc hi hn
    (mul_ne_zero (petzWeight_pos t).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr ht)))
  rw [hf, Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hp, rfl⟩

private def ones (ι : Type*) : Matrix ι ι ℂ :=
  vecMulVec (1 : ι → ℂ) (star (1 : ι → ℂ))

private theorem ones_apply {ι : Type*} (i j : ι) : ones ι i j = 1 := by
  simp [ones]

private theorem ones_form {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    star x ⬝ᵥ (ones ι *ᵥ x) = Complex.ofReal (‖∑ i, x i‖ ^ 2) := by
  rw [ones, Matrix.vecMulVec_mulVec, dotProduct_smul, star_dotProduct_ones]
  have hs : star (1 : ι → ℂ) ⬝ᵥ x = ∑ i, x i := by simp [dotProduct]
  rw [hs]
  simp only [op_smul_eq_mul, Complex.star_def]
  simpa only [Complex.ofReal_pow] using Complex.conj_mul' (∑ i, x i)

private theorem difference_posSemidef {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ}
    (hK : K.IsHermitian) {c : ℝ}
    (h : ∀ x : ι → ℂ, ‖∑ i, x i‖ ^ 2 ≤ c * (star x ⬝ᵥ (K *ᵥ x)).re) :
    (c • K - ones ι).PosSemidef := by
  have hJ : (ones ι).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star (1 : ι → ℂ)).isHermitian
  have hD := (hK.smul (show IsSelfAdjoint c from rfl)).sub hJ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hD, fun x => ?_⟩
  rw [Complex.nonneg_iff]
  constructor
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, ones_form]
    simpa only [Complex.sub_re, Complex.smul_re, Complex.ofReal_re, smul_eq_mul] using
      sub_nonneg.mpr (h x)
  · have hi := congrArg Complex.im (hD.star_dotProduct_mulVec_comm x x)
    simp only [Complex.star_def, Complex.conj_im] at hi
    linarith

private theorem logGram_card_bound {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    (((distinctFrequencies (fun i => Real.log (q i))).card : ℝ) • logGram q - ones ι).PosSemidef := by
  apply difference_posSemidef (logGram_hermitian q)
  intro x
  have hb := (PetzLogisticEvaluation.weighted_evaluation (fun i => Real.log (q i)) x).2
  rw [(logGram_energy q hq x).2, Complex.ofReal_re]
  simpa [exponentialSum] using hb

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Q : Matrix ι ι ℂ}

private abbrev levels (hQ : Q.PosDef) : ι → ℝ := hQ.isHermitian.eigenvalues

/-- The set of distinct values of the log of the retained reference spectrum. -/
def slopes (hQ : Q.PosDef) : Finset ℝ :=
  distinctFrequencies (fun i => Real.log (levels hQ i))

private abbrev basisUnitary (hQ : Q.PosDef) := hQ.isHermitian.eigenvectorUnitary

private def inBasis (hQ : Q.PosDef) (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  star (basisUnitary hQ : Matrix ι ι ℂ) * Z * (basisUnitary hQ : Matrix ι ι ℂ)

private theorem inBasis_posSemidef_iff (hQ : Q.PosDef) (Z : Matrix ι ι ℂ) :
    (inBasis hQ Z).PosSemidef ↔ Z.PosSemidef :=
  (Unitary.isUnit_coe (U := basisUnitary hQ)).posSemidef_star_left_conjugate_iff

private theorem logDeriv_inBasis_entry (hQ : Q.PosDef) (Z : Matrix ι ι ℂ) (i j : ι) :
    inBasis hQ (logDeriv Q Z) i j =
      (logDivDiff (levels hQ i) (levels hQ j) : ℂ) * inBasis hQ Z i j := by
  have hentry := AnchorMeasurement.logDeriv_entry hQ Z i j
  rw [inverseMean, pair_kernel_eval _ _ (hQ.eigenvalues_pos i) (hQ.eigenvalues_pos j)] at hentry
  simpa only [AnchorMeasurement.inBasis, Unitary.conjStarAlgAut_symm_apply,
    Unitary.coe_star, inBasis, basisUnitary, levels, logDivDiff] using hentry

private def invRootDiagonal (hQ : Q.PosDef) : Matrix ι ι ℂ :=
  diagonal fun i => (((Real.sqrt (levels hQ i))⁻¹ : ℝ) : ℂ)

private theorem inverseSqrt_eq (hQ : Q.PosDef) :
    mpow Q (-(1 / 2 : ℝ)) =
      (basisUnitary hQ : Matrix ι ι ℂ) * invRootDiagonal hQ *
        star (basisUnitary hQ : Matrix ι ι ℂ) := by
  rw [mpow, hQ.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag :
      (diagonal fun i => ((levels hQ i ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
        invRootDiagonal hQ := by
    unfold invRootDiagonal
    congr 1
    funext i
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (hQ.eigenvalues_pos i).le]
  simp only [basisUnitary, levels, RCLike.ofReal_eq_complex_ofReal, Unitary.coe_star]
  rw [show diagonal (Complex.ofReal ∘ (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) ∘ levels hQ) =
    invRootDiagonal hQ from hdiag]

private theorem congruence_inBasis (hQ : Q.PosDef) (Z : Matrix ι ι ℂ) :
    inBasis hQ (mpow Q (-(1 / 2 : ℝ)) * Z * mpow Q (-(1 / 2 : ℝ))) =
      invRootDiagonal hQ * inBasis hQ Z * invRootDiagonal hQ := by
  let U : Matrix ι ι ℂ := basisUnitary hQ
  let D := invRootDiagonal hQ
  have huu : star U * U = 1 := Unitary.coe_star_mul_self (basisUnitary hQ)
  rw [inverseSqrt_eq hQ]
  change star U * ((U * D * star U) * Z * (U * D * star U)) * U =
    D * (star U * Z * U) * D
  calc
    _ = (star U * U) * D * (star U * Z * U) * D * (star U * U) := by noncomm_ring
    _ = _ := by rw [huu, one_mul, mul_one]

private theorem difference_inBasis (hQ : Q.PosDef) (Z : Matrix ι ι ℂ) (c : ℝ) :
    inBasis hQ (c • logDeriv Q Z - mpow Q (-(1 / 2 : ℝ)) * Z * mpow Q (-(1 / 2 : ℝ))) =
      (c • logGram (levels hQ) - ones ι) ⊙
        (invRootDiagonal hQ * inBasis hQ Z * invRootDiagonal hQ) := by
  have hlin :
      inBasis hQ (c • logDeriv Q Z - mpow Q (-(1 / 2 : ℝ)) * Z * mpow Q (-(1 / 2 : ℝ))) =
        c • inBasis hQ (logDeriv Q Z) -
          inBasis hQ (mpow Q (-(1 / 2 : ℝ)) * Z * mpow Q (-(1 / 2 : ℝ))) := by
    simp only [inBasis, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hlin, congruence_inBasis]
  ext i j : 1
  have hi : (Real.sqrt (levels hQ i) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (hQ.eigenvalues_pos i)).ne'
  have hj : (Real.sqrt (levels hQ j) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (hQ.eigenvalues_pos j)).ne'
  simp only [Matrix.sub_apply, Matrix.smul_apply, logDeriv_inBasis_entry, Matrix.hadamard_apply,
    logGram, Matrix.of_apply, ones_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    invRootDiagonal, Complex.ofReal_mul, Complex.ofReal_inv, Complex.real_smul]
  field_simp [hi, hj] <;> ring

private theorem logDeriv_order_of_kernel (hQ : Q.PosDef) {Z : Matrix ι ι ℂ}
    (hZ : Z.PosSemidef) {c : ℝ} (hc : (c • logGram (levels hQ) - ones ι).PosSemidef) :
    mpow Q (-(1 / 2 : ℝ)) * Z * mpow Q (-(1 / 2 : ℝ)) ≤ c • logDeriv Q Z := by
  have hB : (inBasis hQ Z).PosSemidef := (inBasis_posSemidef_iff hQ Z).2 hZ
  have hD : (invRootDiagonal hQ)ᴴ = invRootDiagonal hQ := by
    simp [invRootDiagonal, Matrix.diagonal_conjTranspose, Pi.star_apply, Complex.star_def]
  have hp := hB.mul_mul_conjTranspose_same (invRootDiagonal hQ)
  rw [hD] at hp
  apply Matrix.le_iff.mpr
  apply (inBasis_posSemidef_iff hQ _).mp
  rw [difference_inBasis]
  exact hc.hadamard hp

/-- PSD comparison (1) at the number of distinct retained slopes. All entries
within a repeated spectral block use the diagonal divided difference. -/
theorem inverseSqrt_congruence_le_distinct_slopes (hQ : Q.PosDef)
    {Z : Matrix ι ι ℂ} (hZ : Z.PosSemidef) :
    mpow Q (-(1 / 2 : ℝ)) * Z * mpow Q (-(1 / 2 : ℝ)) ≤
      ((slopes hQ).card : ℝ) • logDeriv Q Z :=
  logDeriv_order_of_kernel hQ hZ (logGram_card_bound _ hQ.eigenvalues_pos)

private theorem trace_pair_le {A B P : Matrix ι ι ℂ} (hP : P.PosSemidef) (h : A ≤ B) :
    (P * A).trace.re ≤ (P * B).trace.re := by
  have hn := RHLinalg.trace_mul_nonneg_of_posSemidef hP (Matrix.le_iff.mp h)
  exact sub_nonneg.mp (by simpa only [Matrix.mul_sub, Matrix.trace_sub,
    Complex.sub_re, RCLike.re_eq_complex_re] using hn)

private theorem rareMass_le_of_order {P Z : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hZ : Z.PosSemidef) {c : ℝ}
    (h : mpow Q (-(1 / 2 : ℝ)) * Z * mpow Q (-(1 / 2 : ℝ)) ≤ c • logDeriv Q Z) :
    (rareRecovery P Q Z).trace.re ≤ c * (P * logDeriv Q Z).trace.re := by
  rw [trace_rare_recovery P Q Z hZ]
  have ht := trace_pair_le hP h
  simpa only [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] using ht

/-- The rare mass comparison `r ≤ m * a` for positive inputs and targets,
with `m` the number of distinct retained log slopes. -/
private theorem rareMass_le_distinct_slopes (hQ : Q.PosDef) {P Z : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hZ : Z.PosSemidef) :
    (rareRecovery P Q Z).trace.re ≤ ((slopes hQ).card : ℝ) * (P * logDeriv Q Z).trace.re :=
  rareMass_le_of_order hP hZ (inverseSqrt_congruence_le_distinct_slopes hQ hZ)

/-- The retained Gram matrix indexed by one label per distinct spectral value. -/
def distinctGram (hQ : Q.PosDef) : Matrix (slopes hQ) (slopes hQ) ℂ :=
  logGram (fun l : slopes hQ => Real.exp l.val)

/-- The inverse-Gram vector whose entries sum to the sharp coefficient. -/
private def inverseGramVector (hQ : Q.PosDef) : slopes hQ → ℂ :=
  (distinctGram hQ)⁻¹ *ᵥ (1 : slopes hQ → ℂ)

/-- The optimal constant `1ᴴ K⁻¹ 1` on a nonempty retained spectrum. -/
def optimalConstant (hQ : Q.PosDef) : ℝ :=
  (∑ l : slopes hQ, inverseGramVector hQ l).re

private def slopeLabel (hQ : Q.PosDef) (i : ι) : slopes hQ :=
  ⟨Real.log (levels hQ i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

private theorem slopeLabel_surjective (hQ : Q.PosDef) : Function.Surjective (slopeLabel hQ) := by
  intro l
  have hl : l.val ∈ Finset.univ.image (fun i => Real.log (levels hQ i)) := l.property
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hl
  exact ⟨i, Subtype.ext hi⟩

private theorem ambient_gram (hQ : Q.PosDef) :
    (distinctGram hQ).submatrix (slopeLabel hQ) (slopeLabel hQ) = logGram (levels hQ) := by
  ext i j : 1
  simp only [distinctGram, Matrix.submatrix_apply, logGram, Matrix.of_apply, slopeLabel,
    Real.exp_log (hQ.eigenvalues_pos i), Real.exp_log (hQ.eigenvalues_pos j)]

private theorem distinctGram_posDef (hQ : Q.PosDef) : (distinctGram hQ).PosDef :=
  logGram_posDef _ (fun _ => Real.exp_pos _) (Real.exp_injective.comp Subtype.val_injective)

private theorem inverseGramVector_solves (hQ : Q.PosDef) :
    distinctGram hQ *ᵥ inverseGramVector hQ = (1 : slopes hQ → ℂ) := by
  have hd := (Matrix.isUnit_iff_isUnit_det (distinctGram hQ)).mp (distinctGram_posDef hQ).isUnit
  rw [inverseGramVector, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]

private theorem inverseGramVector_value [Nonempty ι] (hQ : Q.PosDef) :
    (∑ l : slopes hQ, inverseGramVector hQ l) = (optimalConstant hQ : ℂ) ∧
      0 < optimalConstant hQ := by
  let b := inverseGramVector hQ
  have hb : b ≠ 0 := by
    intro he
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := inverseGramVector_solves hQ
    change distinctGram hQ *ᵥ b = 1 at h
    rw [he, Matrix.mulVec_zero] at h
    have h' := congrFun h (slopeLabel hQ i)
    exact (zero_ne_one : (0 : ℂ) ≠ 1) h'
  have hp := (distinctGram_posDef hQ).dotProduct_mulVec_pos hb
  rw [show distinctGram hQ *ᵥ b = 1 from inverseGramVector_solves hQ] at hp
  rw [star_dotProduct_ones] at hp
  have hr : 0 < (∑ l, b l).re := by
    simpa only [Complex.star_def, Complex.conj_re] using (Complex.pos_iff.mp hp).1
  have hi : (∑ l, b l).im = 0 := by
    have h := (Complex.pos_iff.mp hp).2
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact ⟨Complex.ext rfl (by simpa using hi), hr⟩

private theorem optimal_kernel_distinct [Nonempty ι] (hQ : Q.PosDef) :
    (optimalConstant hQ • distinctGram hQ - ones (slopes hQ)).PosSemidef := by
  apply difference_posSemidef (distinctGram_posDef hQ).isHermitian
  intro x
  let b := inverseGramVector hQ
  have hcs :=
    D5.S3.Quantum.Measurement.DetectorSensorDickeOptimality.psd_cauchy_schwarz
      (distinctGram hQ) (distinctGram_posDef hQ).posSemidef x b
  rw [show distinctGram hQ *ᵥ b = 1 from inverseGramVector_solves hQ,
    star_dotProduct_ones, star_dotProduct_ones,
    show (∑ l, b l) = (optimalConstant hQ : ℂ) from (inverseGramVector_value hQ).1] at hcs
  simpa only [Complex.star_def, Complex.norm_conj, Complex.conj_ofReal, Complex.ofReal_re,
    mul_comm] using hcs

/-- The optimal fixed-spectrum PSD comparison, including all repeated eigenspaces. -/
theorem inverseSqrt_congruence_le_optimal [Nonempty ι] (hQ : Q.PosDef)
    {Z : Matrix ι ι ℂ} (hZ : Z.PosSemidef) :
    mpow Q (-(1 / 2 : ℝ)) * Z * mpow Q (-(1 / 2 : ℝ)) ≤ optimalConstant hQ • logDeriv Q Z := by
  apply logDeriv_order_of_kernel hQ hZ
  have h := (optimal_kernel_distinct hQ).submatrix (slopeLabel hQ)
  convert h using 1
  ext i j : 1
  have he := congrArg (fun M : Matrix ι ι ℂ => M i j) (ambient_gram hQ)
  change distinctGram hQ (slopeLabel hQ i) (slopeLabel hQ j) =
    logGram (levels hQ) i j at he
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, ones_apply, he]

/-- Trace-pairing form of the optimal bound for the actual rare Petz mass. -/
theorem rareMass_le_optimal [Nonempty ι] (hQ : Q.PosDef) {P Z : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hZ : Z.PosSemidef) :
    (rareRecovery P Q Z).trace.re ≤ optimalConstant hQ * (P * logDeriv Q Z).trace.re :=
  rareMass_le_of_order hP hZ (inverseSqrt_congruence_le_optimal hQ hZ)

private theorem outer_trace_pair {l : Type*} [Fintype l] (b : l → ℂ) (A : Matrix l l ℂ) :
    (vecMulVec b (star b) * A).trace = star b ⬝ᵥ (A *ᵥ b) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, Matrix.dotProduct_mulVec]

/-- A rank-one rare input and a rank-one target give equality. The rare input
uses one eigenvector from each distinct spectral value. -/
theorem rank_one_attains_optimal [Nonempty ι] (hQ : Q.PosDef) :
    ∃ v w : ι → ℂ,
      let Z := vecMulVec v (star v)
      let P := vecMulVec w (star w)
      (P * logDeriv Q Z).trace.re = optimalConstant hQ ∧
        (rareRecovery P Q Z).trace.re = (optimalConstant hQ) ^ 2 := by
  classical
  let s := Function.surjInv (slopeLabel_surjective hQ)
  have hs (l : slopes hQ) : slopeLabel hQ (s l) = l :=
    Function.rightInverse_surjInv (slopeLabel_surjective hQ) l
  let E : Matrix ι (slopes hQ) ℂ := Matrix.of fun i l => if i = s l then 1 else 0
  have hcompress (A : Matrix ι ι ℂ) : Eᴴ * A * E = A.submatrix s s := by
    have hleft (l : slopes hQ) (j : ι) : (Eᴴ * A) l j = A (s l) j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (s l)]
      · simp [Matrix.conjTranspose_apply, E]
      · intro i _ hi
        simp [Matrix.conjTranspose_apply, E, hi]
      · simp
    ext l r : 1
    rw [Matrix.mul_apply, Finset.sum_eq_single (s r)]
    · simp [hleft, E, Matrix.submatrix_apply]
    · intro i _ hi
      simp [E, hi]
    · simp
  let U : Matrix ι ι ℂ := basisUnitary hQ
  let u : ι → ℂ := fun i => if i = s (slopeLabel hQ i) then (Real.sqrt (levels hQ i) : ℂ) else 0
  let b := inverseGramVector hQ
  let v := U *ᵥ u
  let w := (U * E) *ᵥ b
  let Z := vecMulVec v (star v)
  let P := vecMulVec w (star w)
  have hz : Z = U * vecMulVec u (star u) * Uᴴ := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  have hp : P = (U * E) * vecMulVec b (star b) * (U * E)ᴴ := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  have huu : star U * U = 1 := Unitary.coe_star_mul_self (basisUnitary hQ)
  have hzBasis : inBasis hQ Z = vecMulVec u (star u) := by
    rw [hz]
    change star U * (U * vecMulVec u (star u) * star U) * U = _
    calc
      _ = (star U * U) * vecMulVec u (star u) * (star U * U) := by noncomm_ring
      _ = _ := by rw [huu, one_mul, mul_one]
  have hentry (l r : slopes hQ) :
      inBasis hQ Z (s l) (s r) =
        (Real.sqrt (levels hQ (s l)) : ℂ) * (Real.sqrt (levels hQ (s r)) : ℂ) := by
    rw [hzBasis]
    simp [u, hs, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]
  have hpair (A : Matrix ι ι ℂ) :
      (P * A).trace = star b ⬝ᵥ ((inBasis hQ A).submatrix s s *ᵥ b) := by
    let X := U * E
    let V := vecMulVec b (star b)
    have hmid : Xᴴ * A * X = Eᴴ * inBasis hQ A * E := by
      simp only [X, inBasis, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, U]
    calc
      _ = (X * (V * (Xᴴ * A))).trace := by rw [hp]; simp only [X, V, Matrix.mul_assoc]
      _ = ((V * (Xᴴ * A)) * X).trace := Matrix.trace_mul_comm _ _
      _ = (V * (Xᴴ * A * X)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hmid, hcompress, outer_trace_pair]
  have hderiv : (inBasis hQ (logDeriv Q Z)).submatrix s s = distinctGram hQ := by
    have hlevel (l : slopes hQ) : Real.exp l.val = levels hQ (s l) := by
      calc
        Real.exp l.val = Real.exp (slopeLabel hQ (s l)).val :=
          congrArg (fun k : slopes hQ => Real.exp k.val) (hs l).symm
        _ = levels hQ (s l) := Real.exp_log (hQ.eigenvalues_pos _)
    ext l r : 1
    simp only [Matrix.submatrix_apply, logDeriv_inBasis_entry, hentry, distinctGram, logGram,
      Matrix.of_apply, hlevel, Complex.ofReal_mul]
    ring
  have hnorm :
      (inBasis hQ (mpow Q (-(1 / 2 : ℝ)) * Z * mpow Q (-(1 / 2 : ℝ)))).submatrix s s =
        ones (slopes hQ) := by
    rw [congruence_inBasis]
    ext l r : 1
    have hl : (Real.sqrt (levels hQ (s l)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (hQ.eigenvalues_pos (s l))).ne'
    have hr : (Real.sqrt (levels hQ (s r)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (hQ.eigenvalues_pos (s r))).ne'
    simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hentry,
      invRootDiagonal, Complex.ofReal_inv, ones_apply]
    field_simp [hl, hr] <;> ring
  refine ⟨v, w, ?_⟩
  change (P * logDeriv Q Z).trace.re = optimalConstant hQ ∧
    (rareRecovery P Q Z).trace.re = (optimalConstant hQ) ^ 2
  constructor
  · rw [hpair, hderiv, show distinctGram hQ *ᵥ b = 1 from inverseGramVector_solves hQ,
      star_dotProduct_ones,
      show (∑ l, b l) = (optimalConstant hQ : ℂ) from (inverseGramVector_value hQ).1]
    simp [Complex.star_def]
  · rw [trace_rare_recovery P Q Z (Matrix.posSemidef_vecMulVec_self_star v), hpair, hnorm, ones_form,
      show (∑ l, b l) = (optimalConstant hQ : ℂ) from (inverseGramVector_value hQ).1]
    rw [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inverseGramVector_value hQ).2]

/-- The optimal coefficient is the least one valid for every positive rare block
and every positive target in the ambient space. -/
theorem optimalConstant_isLeast [Nonempty ι] (hQ : Q.PosDef) :
    IsLeast {c : ℝ | ∀ P Z : Matrix ι ι ℂ, P.PosSemidef → Z.PosSemidef →
      (rareRecovery P Q Z).trace.re ≤ c * (P * logDeriv Q Z).trace.re} (optimalConstant hQ) := by
  refine ⟨fun P Z hP hZ => rareMass_le_optimal hQ hP hZ, ?_⟩
  intro c hc
  obtain ⟨v, w, hw⟩ := rank_one_attains_optimal hQ
  dsimp only at hw
  obtain ⟨ha, hr⟩ := hw
  have hle := hc _ _ (Matrix.posSemidef_vecMulVec_self_star w) (Matrix.posSemidef_vecMulVec_self_star v)
  rw [ha, hr, pow_two] at hle
  exact le_of_mul_le_mul_right hle (inverseGramVector_value hQ).2

/-- The fixed-spectrum coefficient is also least in the matrix order,
as witnessed by the same ambient rank-one trace pairing. -/
theorem optimalConstant_isLeast_order [Nonempty ι] (hQ : Q.PosDef) :
    IsLeast {c : ℝ | ∀ Z : Matrix ι ι ℂ, Z.PosSemidef →
      mpow Q (-(1 / 2 : ℝ)) * Z * mpow Q (-(1 / 2 : ℝ)) ≤ c • logDeriv Q Z}
      (optimalConstant hQ) := by
  refine ⟨fun Z hZ => inverseSqrt_congruence_le_optimal hQ hZ, ?_⟩
  intro c hc
  exact (optimalConstant_isLeast hQ).2 (fun P Z hP hZ => rareMass_le_of_order hP hZ (hc Z hZ))

/-- The fixed-spectrum coefficient lies between one and the number of distinct slopes. -/
theorem optimalConstant_bounds [Nonempty ι] (hQ : Q.PosDef) :
    1 ≤ optimalConstant hQ ∧ optimalConstant hQ ≤ ((slopes hQ).card : ℝ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := (optimal_kernel_distinct hQ).diag_nonneg (i := slopeLabel hQ i)
  have hd := logGram_diag (fun l : slopes hQ => Real.exp l.val) (fun _ => Real.exp_pos _)
    (slopeLabel hQ i)
  have hdiag : 0 ≤ optimalConstant hQ - 1 := by
    simpa [distinctGram, Matrix.sub_apply, Matrix.smul_apply, hd, ones_apply,
      Complex.real_smul, Complex.sub_re] using (Complex.nonneg_iff.mp h).1
  exact ⟨sub_nonneg.mp hdiag,
    (optimalConstant_isLeast hQ).2 (fun P Z hP hZ => rareMass_le_distinct_slopes hQ hP hZ)⟩

local notation "mat" => CStarMatrix.ofMatrix.symm

/-- The physical rare flag of the ordinary Petz return is bounded by the
sharp retained coefficient times the coarse logarithmic-derivative pairing. -/
theorem physical_rare_flag_le_optimal (d : MatchingData ι) :
    (partialTraceLeft (partialTracePetz (mat (referenceState d).1)
      (partialTraceRight (mat (gibbsState d).1))) 0 0).re ≤
      d.t * (optimalConstant d.Q_pos *
        (mat d.P.1 * logDeriv (mat d.Q.1) d.S).trace.re) := by
  haveI : Nonempty ι := by
    cases isEmpty_or_nonempty ι with
    | inl h =>
      letI := h
      have htrace : (mat d.P.1).trace = 1 := d.P.2.2
      simp [Matrix.trace, Finset.univ_eq_empty] at htrace
    | inr h => exact h
  rw [(physical_rare_flag_weights d).1]
  apply mul_le_mul_of_nonneg_left _ d.t_pos.le
  have h := rareMass_le_optimal d.Q_pos d.P_pos.posSemidef d.S_pos.posSemidef
  rw [trace_rare_recovery (mat d.P.1) (mat d.Q.1) d.S d.S_pos.posSemidef] at h
  exact h

end Matrices

end D5.S3.Quantum.Recovery.PetzRetainedLogWeight
