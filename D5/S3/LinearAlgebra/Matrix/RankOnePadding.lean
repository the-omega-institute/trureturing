/- GID: D5/S3/LinearAlgebra/Matrix/RankOnePadding
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/RankOnePadding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rank-one padding determinants and positive stability for small parameters. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.UniformSpace.Matrix

/-!
# Rank-one padding and positive stability

The padded compression has a scalar resolvent correction in its shifted determinant.

The block decomposition is the one used in Liu, *Unbounded Parameter Thresholds for
Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*,
[Lemma 2.3](https://arxiv.org/abs/2612.00072).
On the closed left half-plane the inverse of the scalar pivot is uniformly bounded.
After division by the positive small parameter, the Schur complement is a shifted
matrix whose distance from the limiting compression tends uniformly to zero.
-/

namespace CtlnCascadePadding

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `I + 𝟙 wᵀ / K` on the core coordinates. -/
noncomputable def paddingMetric (w : ι → ℝ) (K : ℝ) : Matrix ι ι ℂ :=
  1 + (K : ℂ)⁻¹ • Matrix.vecMulVec (1 : ι → ℂ) (fun i => (w i : ℂ))

/-- The limiting core compression after appending the clone of weight `K`. -/
noncomputable def paddedCompression (T : Matrix ι ι ℂ) (w : ι → ℝ) (k K : ℝ) :
    Matrix ι ι ℂ :=
  1 + (k : ℂ) • ((paddingMetric w K)⁻¹ * T)

/-- The scalar resolvent numerator that controls the rank-one correction. -/
noncomputable def resolventScalar (T : Matrix ι ι ℂ) (w : ι → ℝ) (t : ℂ) : ℂ :=
  t * ((fun i => (w i : ℂ)) ⬝ᵥ ((t • (1 : Matrix ι ι ℂ) - T)⁻¹ *ᵥ (1 : ι → ℂ)))

theorem paddingMetric_det (w : ι → ℝ) (K : ℝ) :
    (paddingMetric w K).det = ((1 + K⁻¹ * ∑ i, w i : ℝ) : ℂ) := by
  have hsum : ((fun i => (w i : ℂ)) ⬝ᵥ (1 : ι → ℂ)) = ((∑ i, w i : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.one_apply, mul_one, Complex.ofReal_sum]
  rw [paddingMetric, ← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hsum]
  simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_inv]

/-- Left multiplication by the padding metric reduces the shifted compression to a scaled
rank-one perturbation of the core resolvent pencil. -/
theorem paddedCompression_pencil_factor
    (T : Matrix ι ι ℂ) (w : ι → ℝ) (k K : ℝ) (z t : ℂ)
    (ht : z - 1 = (k : ℂ) * t) (hP : IsUnit (paddingMetric w K).det) :
    paddingMetric w K * (z • (1 : Matrix ι ι ℂ) - paddedCompression T w k K) =
      (k : ℂ) • ((t • (1 : Matrix ι ι ℂ) - T) +
        (t / (K : ℂ)) • Matrix.vecMulVec (1 : ι → ℂ) (fun i => (w i : ℂ))) := by
  calc
    _ = paddingMetric w K *
        (((k : ℂ) * t) • (1 : Matrix ι ι ℂ) - (k : ℂ) • ((paddingMetric w K)⁻¹ * T)) := by
          simp only [paddedCompression, ← ht, sub_smul, one_smul, sub_sub]
    _ = (k : ℂ) • (t • paddingMetric w K - T) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
            Matrix.mul_nonsing_inv_cancel_left _ _ hP, smul_sub, smul_smul]
    _ = _ := by
          rw [paddingMetric, smul_add, smul_smul, ← div_eq_mul_inv, add_sub_right_comm]

/-- The shifted compression determinant factors into the core determinant and one scalar
correction, after clearing the invertible padding metric. -/
theorem paddedCompression_pencil_det
    (T : Matrix ι ι ℂ) (w : ι → ℝ) (k K : ℝ) (z t : ℂ)
    (ht : z - 1 = (k : ℂ) * t) (hP : IsUnit (paddingMetric w K).det)
    (hA : IsUnit (t • (1 : Matrix ι ι ℂ) - T).det) :
    (paddingMetric w K).det * (z • (1 : Matrix ι ι ℂ) - paddedCompression T w k K).det =
      (k : ℂ) ^ Fintype.card ι *
        ((t • (1 : Matrix ι ι ℂ) - T).det * (1 + resolventScalar T w t / (K : ℂ))) := by
  let A := t • (1 : Matrix ι ι ℂ) - T
  let u := (t / (K : ℂ)) • (1 : ι → ℂ)
  let v : ι → ℂ := fun i => (w i : ℂ)
  have hscalar : v ⬝ᵥ (A⁻¹ *ᵥ u) = resolventScalar T w t / (K : ℂ) := by
    simp only [A, u, v, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, resolventScalar,
      div_eq_mul_inv]
    ac_rfl
  have hdet_unit :
      (1 + replicateRow Unit v * replicateCol Unit (A⁻¹ *ᵥ u)).det =
        1 + resolventScalar T w t / (K : ℂ) := by
    calc
      _ = (1 + replicateRow Unit v * replicateCol Unit (A⁻¹ *ᵥ u) : Matrix Unit Unit ℂ) () () :=
        Matrix.det_unique _
      _ = 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) := rfl
      _ = _ := congrArg (fun x : ℂ => 1 + x) hscalar
  rw [← Matrix.det_mul, paddedCompression_pencil_factor T w k K z t ht hP, Matrix.det_smul]
  change (k : ℂ) ^ Fintype.card ι * (A + (t / (K : ℂ)) •
    Matrix.vecMulVec (1 : ι → ℂ) v).det = _
  rw [← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    Matrix.det_add_replicateCol_mul_replicateRow (A := A) hA u v,
    Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, hdet_unit]

/-- A pointwise resolvent bound strictly below the clone weight implies positive stability
of the padded compression. -/
theorem paddedCompression_det_ne_zero_of_lt
    (T : Matrix ι ι ℂ) (w : ι → ℝ) (k K : ℝ)
    (hk : 0 < k) (hw : 0 ≤ ∑ i, w i)
    (hcore : ∀ t : ℂ, t.re ≤ -(1 / k) → (t • (1 : Matrix ι ι ℂ) - T).det ≠ 0)
    (hbound : ∀ t : ℂ, t.re ≤ -(1 / k) → ‖resolventScalar T w t‖ < K)
    (z : ℂ) (hz_nonpos : z.re ≤ 0) :
    (z • (1 : Matrix ι ι ℂ) - paddedCompression T w k K).det ≠ 0 := by
  let t : ℂ := (z - 1) / (k : ℂ)
  have ht : t.re ≤ -(1 / k) := by
    dsimp only [t]
    rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re, ← neg_div]
    have hshift : z.re - 1 ≤ -1 := by
      simpa only [zero_sub] using sub_le_sub_right hz_nonpos (1 : ℝ)
    exact div_le_div_of_nonneg_right hshift hk.le
  have hK : 0 < K := (norm_nonneg _).trans_lt (hbound t ht)
  have hk₀ : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have ht_scale : z - 1 = (k : ℂ) * t := by
    exact (mul_div_cancel₀ (z - 1) hk₀).symm
  have hP : IsUnit (paddingMetric w K).det := by
    rw [isUnit_iff_ne_zero, paddingMetric_det, Complex.ofReal_ne_zero]
    exact (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (inv_nonneg.mpr hK.le) hw)).ne'
  have hnorm : ‖resolventScalar T w t / (K : ℂ)‖ < 1 := by
    rw [Complex.norm_div, Complex.norm_of_nonneg hK.le, div_lt_one₀ hK]
    exact hbound t ht
  have hcorrection : 1 + resolventScalar T w t / (K : ℂ) ≠ 0 := by
    intro hz
    have heq : resolventScalar T w t / (K : ℂ) = -1 := eq_neg_of_add_eq_zero_right hz
    rw [heq, norm_neg, norm_one] at hnorm
    exact (lt_irrefl _) hnorm
  have hproduct := paddedCompression_pencil_det T w k K z t ht_scale hP
    (isUnit_iff_ne_zero.mpr (hcore t ht))
  intro hzero
  rw [hzero, mul_zero] at hproduct
  exact (mul_ne_zero (pow_ne_zero _ hk₀) (mul_ne_zero (hcore t ht) hcorrection)) hproduct.symm

/-- A uniform left-half-plane resolvent bound strictly below the clone weight implies
positive stability of the padded compression. -/
theorem paddedCompression_det_ne_zero
    (T : Matrix ι ι ℂ) (w : ι → ℝ) (k K B : ℝ)
    (hk : 0 < k) (hw : 0 ≤ ∑ i, w i) (hBK : B < K)
    (hcore : ∀ t : ℂ, t.re ≤ -(1 / k) → (t • (1 : Matrix ι ι ℂ) - T).det ≠ 0)
    (hbound : ∀ t : ℂ, t.re ≤ -(1 / k) → ‖resolventScalar T w t‖ ≤ B)
    (z : ℂ) (hz_nonpos : z.re ≤ 0) :
    (z • (1 : Matrix ι ι ℂ) - paddedCompression T w k K).det ≠ 0 :=
  paddedCompression_det_ne_zero_of_lt T w k K hk hw hcore
    (fun t ht => (hbound t ht).trans_lt hBK) z hz_nonpos

end CtlnCascadePadding

namespace CtlnCascadeSmallParameter

open Filter Matrix Set
open scoped Matrix Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A complex square matrix is positive stable if its shifted determinant is nonzero
throughout the closed left half-plane. -/
def PositiveStable (A : Matrix ι ι ℂ) : Prop :=
  ∀ z : ℂ, z.re ≤ 0 → (z • (1 : Matrix ι ι ℂ) - A).det ≠ 0

theorem positiveStable_iff_spectrum {A : Matrix ι ι ℂ} :
    PositiveStable A ↔ spectrum ℂ A ⊆ {z : ℂ | 0 < z.re} := by
  constructor
  · intro h z hz
    change 0 < z.re
    by_contra! hn
    apply (spectrum.mem_iff.mp hz)
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    simpa only [Algebra.algebraMap_eq_smul_one] using h z hn
  · intro h z hz
    have hn : z ∉ spectrum ℂ A := fun hs => (not_lt_of_ge hz) (h hs)
    have hu : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp hn
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)

open scoped Matrix.Norms.Operator in
/-- Stability persists in a neighborhood of a positive-stable finite matrix. -/
private theorem eventually_positiveStable {A : Matrix ι ι ℂ} (hA : PositiveStable A) :
    ∀ᶠ M in 𝓝 A, PositiveStable M := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((upperHemicontinuous_spectrum ℂ (Matrix ι ι ℂ)).forall_isOpen
    A _ hopen (positiveStable_iff_spectrum.mp hA)).mono
      (fun _ h => positiveStable_iff_spectrum.mpr h)

/-- Eliminate the scalar pivot and divide the remaining shifted block by the parameter. -/
private theorem block_shift_det_ne_zero
    (a e z : ℂ) (B : Matrix Unit ι ℂ) (C : Matrix ι Unit ℂ) (D : Matrix ι ι ℂ)
    (hp : z - a ≠ 0) (he : e ≠ 0)
    (hD : ((z / e) • (1 : Matrix ι ι ℂ) -
      (D + (e * (z - a)⁻¹) • (C * B))).det ≠ 0) :
    (z • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) -
      fromBlocks (a • (1 : Matrix Unit Unit ℂ)) (e • B) (e • C) (e • D)).det ≠ 0 := by
  let p := z - a
  have hpInv : (p • (1 : Matrix Unit Unit ℂ)) * (p⁻¹ • (1 : Matrix Unit Unit ℂ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hp, one_smul]
  let pivotInv : Invertible (p • (1 : Matrix Unit Unit ℂ)) :=
    invertibleOfRightInverse _ _ hpInv
  have hpDet : (p • (1 : Matrix Unit Unit ℂ)).det = p := by
    rw [Matrix.det_unique]
    simp
  have hscalar : z • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) =
      fromBlocks (z • (1 : Matrix Unit Unit ℂ)) 0 0 (z • (1 : Matrix ι ι ℂ)) := by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp only [smul_zero]
  have hshift : z • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) -
      fromBlocks (a • (1 : Matrix Unit Unit ℂ)) (e • B) (e • C) (e • D) =
      fromBlocks (p • (1 : Matrix Unit Unit ℂ)) ((-e) • B) ((-e) • C)
        (z • (1 : Matrix ι ι ℂ) - e • D) := by
    rw [hscalar, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [← sub_eq_add_neg, zero_sub, neg_smul, p, sub_smul]
  have hleft : ((-e) • C) * (p⁻¹ • (1 : Matrix Unit Unit ℂ)) = ((-e) * p⁻¹) • C := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hcorrection : (((-e) * p⁻¹) • C) * ((-e) • B) =
      (e * (e * p⁻¹)) • (C * B) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (-e) * p⁻¹ * (-e) = e * (e * p⁻¹) by ring]
  have hschur : (z • (1 : Matrix ι ι ℂ) - e • D) -
      ((-e) • C) * (p⁻¹ • (1 : Matrix Unit Unit ℂ)) * ((-e) • B) =
      e • ((z / e) • (1 : Matrix ι ι ℂ) - (D + (e * p⁻¹) • (C * B))) := by
    rw [hleft, hcorrection, smul_sub, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ z he, sub_sub]
  rw [hshift, Matrix.det_fromBlocks₁₁, invOf_eq_right_inv hpInv, hschur, hpDet, Matrix.det_smul]
  exact mul_ne_zero hp (mul_ne_zero (pow_ne_zero _ he) hD)

/-- A block matrix with a positive limiting scalar pivot and positive-stable limiting
compression is positive stable for all sufficiently small positive parameters. -/
theorem positiveStable_fromBlocks_small_parameter
    (a : ℝ → ℂ) (B : ℝ → Matrix Unit ι ℂ) (C : ℝ → Matrix ι Unit ℂ)
    (D : ℝ → Matrix ι ι ℂ)
    (ha : ContinuousAt a 0) (hB : ContinuousAt B 0) (hC : ContinuousAt C 0)
    (hD : ContinuousAt D 0) (ha₀ : 0 < (a 0).re) (hD₀ : PositiveStable (D 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      PositiveStable (fromBlocks (a ε • (1 : Matrix Unit Unit ℂ))
        ((ε : ℂ) • B ε) ((ε : ℂ) • C ε) ((ε : ℂ) • D ε)) := by
  let margin := (a 0).re / 2
  have hmargin : 0 < margin := half_pos ha₀
  have haNear : ∀ᶠ ε in 𝓝 (0 : ℝ), margin < (a ε).re :=
    (Complex.continuous_re.continuousAt.comp ha).tendsto.eventually
      (Ioi_mem_nhds (half_lt_self ha₀))
  let correction (ε : ℝ) (r : ℂ) := D ε + ((ε : ℂ) * r) • (C ε * B ε)
  have hstableNear : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ r ∈ Metric.closedBall (0 : ℂ) margin⁻¹, PositiveStable (correction ε r) := by
    refine (isCompact_closedBall (0 : ℂ) margin⁻¹).eventually_forall_of_forall_eventually ?_
    intro r _
    have hmul : Continuous (fun x : Matrix ι Unit ℂ × Matrix Unit ι ℂ => x.1 * x.2) :=
      continuous_fst.matrix_mul continuous_snd
    have hfst : ContinuousAt (Prod.fst : ℝ × ℂ → ℝ) (0, r) := continuousAt_fst
    have hpair : ContinuousAt (fun x : ℝ × ℂ => (C x.1, B x.1)) (0, r) := by
      have hCfst := ContinuousAt.comp (x := ((0 : ℝ), r)) (f := Prod.fst) (g := C) hC hfst
      have hBfst := ContinuousAt.comp (x := ((0 : ℝ), r)) (f := Prod.fst) (g := B) hB hfst
      exact hCfst.prodMk hBfst
    have hCB : ContinuousAt (fun x : ℝ × ℂ => C x.1 * B x.1) (0, r) :=
      hmul.continuousAt.comp hpair
    have hcast : ContinuousAt (fun x : ℝ × ℂ => (x.1 : ℂ)) (0, r) :=
      Complex.continuous_ofReal.continuousAt.comp hfst
    have hscalar : ContinuousAt (fun x : ℝ × ℂ => (x.1 : ℂ) * x.2) (0, r) :=
      hcast.mul continuousAt_snd
    have hcont : ContinuousAt (fun x : ℝ × ℂ => correction x.1 x.2) (0, r) := by
      have hDfst := ContinuousAt.comp (x := ((0 : ℝ), r)) (f := Prod.fst) (g := D) hD hfst
      exact hDfst.add (hscalar.smul hCB)
    have hzero : correction 0 r = D 0 := by simp [correction]
    have hlocal := eventually_positiveStable hD₀
    rw [← hzero] at hlocal
    exact hcont.tendsto.eventually hlocal
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (haNear.and hstableNear)
  refine ⟨δ, hδ, fun ε hε hεδ z hz => ?_⟩
  have hdist : dist ε (0 : ℝ) < δ := by simpa [Real.dist_eq, abs_of_pos hε] using hεδ
  obtain ⟨haε, hstableε⟩ := hnear hdist
  have hpNorm : margin ≤ ‖z - a ε‖ := calc
    margin ≤ -(z - a ε).re := by rw [Complex.sub_re]; linarith only [haε, hz]
    _ ≤ |(z - a ε).re| := neg_le_abs _
    _ ≤ ‖z - a ε‖ := Complex.abs_re_le_norm _
  have hp : z - a ε ≠ 0 := norm_pos_iff.mp (hmargin.trans_le hpNorm)
  have hr : (z - a ε)⁻¹ ∈ Metric.closedBall (0 : ℂ) margin⁻¹ := by
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_anti₀ hmargin hpNorm
  have hzScaled : (z / (ε : ℂ)).re ≤ 0 := by
    rw [Complex.div_ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg hz hε.le
  exact block_shift_det_ne_zero _ _ _ _ _ _ hp (Complex.ofReal_ne_zero.mpr hε.ne')
    (hstableε _ hr _ hzScaled)

/-- Given coordinates separating the positive rank-one direction from the kernel of the
leading matrix, positive stability of the limiting compression implies positive stability
of the full perturbed matrix for all sufficiently small positive parameters. The compression
is the lower-right block of the perturbing matrix in these coordinates. -/
theorem positiveStable_rankOne_small_parameter
    {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℂ) (B : ℝ → Matrix n n ℂ) (c : ℝ → ℂ) (a : ℂ)
    (P : Matrix (Unit ⊕ ι) n ℂ) (Q : Matrix n (Unit ⊕ ι) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hR : P * R * Q = fromBlocks (a • (1 : Matrix Unit Unit ℂ)) 0 0 0)
    (hB : ContinuousAt B 0) (hc : ContinuousAt c 0) (ha : 0 < (c 0 * a).re)
    (hcomp : PositiveStable (P * B 0 * Q).toBlocks₂₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      PositiveStable (c ε • R + (ε : ℂ) • B ε) := by
  let G (ε : ℝ) := P * B ε * Q
  let pivot (ε : ℝ) := c ε * a + (ε : ℂ) * G ε (Sum.inl ()) (Sum.inl ())
  have hL : Continuous (fun V : Matrix n n ℂ => P * V) :=
    continuous_const.matrix_mul continuous_id
  have hRight : Continuous (fun V : Matrix (Unit ⊕ ι) n ℂ => V * Q) :=
    continuous_id.matrix_mul continuous_const
  have hG : ContinuousAt G 0 := hRight.continuousAt.comp (hL.continuousAt.comp hB)
  have hEntry : Continuous (fun V : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ =>
      V (Sum.inl ()) (Sum.inl ())) := continuous_apply_apply _ _
  have hPivot : ContinuousAt pivot 0 := (hc.mul continuousAt_const).add
    (Complex.continuous_ofReal.continuousAt.mul (hEntry.continuousAt.comp hG))
  have h₁₂ : Continuous (fun V : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ => V.toBlocks₁₂) :=
    continuous_id.matrix_submatrix Sum.inl Sum.inr
  have h₂₁ : Continuous (fun V : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ => V.toBlocks₂₁) :=
    continuous_id.matrix_submatrix Sum.inr Sum.inl
  have h₂₂ : Continuous (fun V : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ => V.toBlocks₂₂) :=
    continuous_id.matrix_submatrix Sum.inr Sum.inr
  obtain ⟨δ, hδ, hstable⟩ := positiveStable_fromBlocks_small_parameter pivot
    (fun ε => (G ε).toBlocks₁₂) (fun ε => (G ε).toBlocks₂₁) (fun ε => (G ε).toBlocks₂₂)
    hPivot (h₁₂.continuousAt.comp hG) (h₂₁.continuousAt.comp hG) (h₂₂.continuousAt.comp hG)
    (by simpa [pivot] using ha) hcomp
  refine ⟨δ, hδ, fun ε hε hεδ z hz => ?_⟩
  let A := c ε • R + (ε : ℂ) • B ε
  have h₁₁ : (G ε).toBlocks₁₁ =
      G ε (Sum.inl ()) (Sum.inl ()) • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    cases i
    cases j
    simp [Matrix.toBlocks₁₁]
  have hform : P * A * Q = fromBlocks (pivot ε • (1 : Matrix Unit Unit ℂ))
      ((ε : ℂ) • (G ε).toBlocks₁₂) ((ε : ℂ) • (G ε).toBlocks₂₁)
      ((ε : ℂ) • (G ε).toBlocks₂₂) := calc
    P * A * Q = c ε • (P * R * Q) + (ε : ℂ) • G ε := by
      simp only [A, G, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by
      rw [hR]
      conv_lhs =>
        rw [Matrix.fromBlocks_smul, ← Matrix.fromBlocks_toBlocks (G ε),
          Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
      simp only [smul_zero, zero_add, h₁₁, smul_smul, ← add_smul, pivot]
  have hshift : P * (z • (1 : Matrix n n ℂ) - A) * Q =
      z • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) - P * A * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ]
  change (z • (1 : Matrix n n ℂ) - A).det ≠ 0
  rw [← Matrix.det_conj_of_mul_eq_one hPQ hQP, hshift, hform]
  exact hstable ε hε hεδ z hz

end CtlnCascadeSmallParameter
