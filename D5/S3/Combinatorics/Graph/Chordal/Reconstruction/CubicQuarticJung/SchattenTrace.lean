/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicQuarticJung/SchattenTrace
   generality: G
   mirror-B: none(waiver:covered-by-cubic-and-quartic-schatten-exact-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hermitian-part contractions and trace tangents for fourth and sixth powers. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Fourth- and sixth-power Schatten trace costs in order four -/

namespace SimpleGraph.CubicQuarticJung

open Matrix Complex
open scoped BigOperators

/-- Complex matrices of order four. -/
abbrev Matrix4 := Matrix (Fin 4) (Fin 4) ℂ

/-- The fourth power of the Schatten-4 norm, with unnormalized trace. -/
noncomputable def schatten4Pow (A : Matrix4) : ℝ := (((Aᴴ * A) ^ 2).trace).re

/-- The sixth power of the Schatten-6 norm, with unnormalized trace. -/
noncomputable def schatten6Pow (A : Matrix4) : ℝ := (((Aᴴ * A) ^ 3).trace).re

/-- The Hermitian part of a complex matrix. -/
noncomputable def hermitianPart4 (A : Matrix4) : Matrix4 :=
  ((1 / 2 : ℝ) : ℂ) • (A + Aᴴ)

theorem schatten4Pow_of_hermitian {A : Matrix4} (hA : A.IsHermitian) :
    schatten4Pow A = (A ^ 4).trace.re := by
  unfold schatten4Pow
  rw [hA.eq, ← pow_two, ← pow_mul]

theorem schatten6Pow_of_hermitian {A : Matrix4} (hA : A.IsHermitian) :
    schatten6Pow A = (A ^ 6).trace.re := by
  unfold schatten6Pow
  rw [hA.eq, ← pow_two, ← pow_mul]

private theorem hermitianPart4_isHermitian (A : Matrix4) : (hermitianPart4 A).IsHermitian := by
  simp only [hermitianPart4, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, Complex.star_def,
    Complex.conj_ofReal, add_comm]

private theorem hermitianPart4_sub (A B : Matrix4) :
    hermitianPart4 (A - B) = hermitianPart4 A - hermitianPart4 B := by
  unfold hermitianPart4
  rw [Matrix.conjTranspose_sub, ← smul_sub]
  congr 1
  abel

private theorem hermitianPart4_of_hermitian {A : Matrix4} (hA : A.IsHermitian) :
    hermitianPart4 A = A := by
  unfold hermitianPart4
  rw [hA.eq, ← two_smul ℂ A, smul_smul]
  norm_num

private abbrev BlockMatrix := Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ

private def upperBlock (A : Matrix4) : BlockMatrix := Matrix.fromBlocks A 0 0 0

private def blockReindex : BlockMatrix ≃ₐ[ℂ] QuarticJung.Matrix6 :=
  Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv

private def pad (A : Matrix4) : QuarticJung.Matrix6 := blockReindex (upperBlock A)

private theorem pad_add (A B : Matrix4) : pad (A + B) = pad A + pad B := by
  unfold pad
  rw [← map_add]
  simp only [upperBlock, Matrix.fromBlocks_add, add_zero]

private theorem pad_sub (A B : Matrix4) : pad (A - B) = pad A - pad B := by
  unfold pad
  rw [← map_sub]
  congr 1
  ext (i | i) (j | j) <;> simp [upperBlock]

private theorem pad_smul (r : ℂ) (A : Matrix4) : pad (r • A) = r • pad A := by
  unfold pad
  rw [← map_smul]
  simp only [upperBlock, Matrix.fromBlocks_smul, smul_zero]

private theorem pad_mul (A B : Matrix4) : pad (A * B) = pad A * pad B := by
  unfold pad
  rw [← map_mul]
  simp only [upperBlock, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]

private theorem pad_pow (A : Matrix4) {k : ℕ} (hk : k ≠ 0) : pad (A ^ k) = pad A ^ k := by
  unfold pad
  rw [← map_pow]
  simp only [upperBlock, Matrix.fromBlocks_diagonal_pow, zero_pow hk]

private theorem pad_adjoint (A : Matrix4) : pad Aᴴ = (pad A)ᴴ := by
  change reindex _ _ (upperBlock Aᴴ) = (reindex _ _ (upperBlock A))ᴴ
  rw [Matrix.conjTranspose_reindex]
  simp only [upperBlock, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]

private theorem pad_trace (A : Matrix4) : (pad A).trace = A.trace := by
  let e : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv
  change (∑ i : Fin 6, upperBlock A (e.symm i) (e.symm i)) = A.trace
  calc
    _ = ∑ i : Fin 4 ⊕ Fin 2, upperBlock A i i := by
      rw [← e.sum_comp]
      simp only [e.symm_apply_apply]
    _ = _ := by simp [upperBlock, Matrix.trace, Fintype.sum_sum_type]

private theorem pad_schatten4 (A : Matrix4) :
    QuarticJung.schatten4Pow (pad A) = schatten4Pow A := by
  unfold QuarticJung.schatten4Pow schatten4Pow
  rw [← pad_adjoint A, ← pad_mul Aᴴ A, ← pad_pow (Aᴴ * A) (k := 2) (by decide), pad_trace]

private theorem pad_hermitianPart (A : Matrix4) :
    pad (hermitianPart4 A) = QuarticJung.hermitianPart (pad A) := by
  simp only [hermitianPart4, QuarticJung.hermitianPart, pad_smul, pad_add, pad_adjoint]

/-- The fourth-power contraction follows by padding with a zero block. -/
private theorem schatten4Pow_hermitianPart_le (A : Matrix4) :
    schatten4Pow (hermitianPart4 A) ≤ schatten4Pow A := by
  rw [← pad_schatten4, ← pad_schatten4 A, pad_hermitianPart]
  have half : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [QuarticJung.hermitianPart, half]
  exact (QuarticJung.hermitianPart_properties (pad A) 0).2.2.2

/-- The quartic trace tangent in order four follows by padding with a zero block. -/
theorem hermitian_quartic_tangent {X Z : Matrix4}
    (hX : X.IsHermitian) (hZ : Z.IsHermitian) :
    (X ^ 4).trace.re - 4 * (X ^ 3 * Z).trace.re ≤ ((X - Z) ^ 4).trace.re := by
  have pad_h (A : Matrix4) (hA : A.IsHermitian) : (pad A).IsHermitian := by
    rw [Matrix.IsHermitian, ← pad_adjoint, hA.eq]
  have h := QuarticJung.hermitian_quartic_tangent (pad_h X hX) (pad_h Z hZ)
  rw [← pad_pow X (k := 4) (by decide), ← pad_pow X (k := 3) (by decide),
    ← pad_mul (X ^ 3) Z, ← pad_sub X Z, ← pad_pow (X - Z) (k := 4) (by decide),
    pad_trace (X ^ 4), pad_trace (X ^ 3 * Z), pad_trace ((X - Z) ^ 4)] at h
  exact h

private noncomputable def traceRe : Matrix4 →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap (Fin 4) ℝ ℂ)

private theorem tr_comm (A B : Matrix4) : traceRe (A * B) = traceRe (B * A) :=
  congrArg Complex.re (Matrix.trace_mul_comm A B)

private theorem tr_swap_pairs (A B C D : Matrix4) :
    traceRe (A * B * C * D) = traceRe (C * D * A * B) :=
  (congrArg traceRe (Matrix.mul_assoc (A * B) C D)).trans
    ((tr_comm (A * B) (C * D)).trans
      (congrArg traceRe (Matrix.mul_assoc (C * D) A B).symm))

private theorem tr_cycle (A B C : Matrix4) : traceRe (A * B * C) = traceRe (C * A * B) :=
  congrArg Complex.re (Matrix.trace_mul_cycle A B C)

/-- The squared Frobenius norm, expressed as a Gram trace. -/
noncomputable def frobeniusSq4 (A : Matrix4) : ℝ := traceRe (Aᴴ * A)

private theorem frobenius_nonneg (A : Matrix4) : 0 ≤ frobeniusSq4 A := by
  change 0 ≤ (Matrix.trace (Aᴴ * A)).re
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    Matrix.conjTranspose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    simpa only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using
      sq_nonneg ‖A j i‖

private theorem frobenius_mul {A B : Matrix4} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    frobeniusSq4 (A * B) = traceRe (A ^ 2 * B ^ 2) := by
  simp only [frobeniusSq4, Matrix.conjTranspose_mul, hA.eq, hB.eq, pow_two]
  simpa only [Matrix.mul_assoc] using tr_comm B (A * A * B)

private theorem trace_cube_add (A B : Matrix4) :
    traceRe ((A + B) ^ 3) =
      traceRe (A ^ 3) + 3 * traceRe (A ^ 2 * B) + 3 * traceRe (A * B ^ 2) +
        traceRe (B ^ 3) := by
  have h₁ : traceRe (A * B * A) = traceRe (A ^ 2 * B) := by
    rw [tr_cycle, ← pow_two]
  have h₂ : traceRe (B * A * B) = traceRe (A * B ^ 2) := by
    rw [tr_cycle, ← pow_two, tr_comm]
  have h : (A + B) ^ 3 = A ^ 3 + (A ^ 2 * B + A * B * A + B * A ^ 2) +
      (A * B ^ 2 + B * A * B + B ^ 2 * A) + B ^ 3 := by
    noncomm_ring
  simp only [h, map_add, h₁, h₂, tr_comm B (A ^ 2), tr_comm (B ^ 2) A]
  ring

private theorem trace_cube_average (P Q : Matrix4) :
    (traceRe ((P + Q) ^ 3) + traceRe ((P - Q) ^ 3)) / 2 =
      traceRe (P ^ 3) + 3 * traceRe (P * Q ^ 2) := by
  rw [sub_eq_add_neg, trace_cube_add P Q, trace_cube_add P (-Q)]
  have h₃ : (-Q) ^ 3 = -(Q ^ 3) := by noncomm_ring
  simp only [h₃, neg_sq, mul_neg, map_neg]
  ring

private theorem trace_gram_reverse (A : Matrix4) :
    traceRe ((A * Aᴴ) ^ 3) = traceRe ((Aᴴ * A) ^ 3) := by
  simpa only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc] using
    tr_comm A (Aᴴ * A * Aᴴ * A * Aᴴ)

private theorem trace_gram_cubic_terms {H K Q : Matrix4}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hQ : Q.IsHermitian) :
    traceRe ((H ^ 2 + K ^ 2) ^ 3) + 3 * traceRe ((H ^ 2 + K ^ 2) * Q ^ 2) =
      traceRe (H ^ 6) + 3 * frobeniusSq4 (H ^ 2 * K) + 3 * frobeniusSq4 (H * K ^ 2) +
      frobeniusSq4 (K ^ 3) + 3 * frobeniusSq4 (H * Q) + 3 * frobeniusSq4 (K * Q) := by
  rw [trace_cube_add, add_mul, map_add, frobenius_mul (hH.pow 2) hK,
    frobenius_mul hH (hK.pow 2), frobenius_mul hH hQ, frobenius_mul hK hQ]
  rw [frobeniusSq4, (hK.pow 3).eq, ← pow_two]
  norm_num only [← pow_mul]
  ring

/-- The Hermitian projection decreases the sixth-power Schatten cost. -/
private theorem schatten6Pow_hermitianPart_le (A : Matrix4) :
    schatten6Pow (hermitianPart4 A) ≤ schatten6Pow A := by
  let H := hermitianPart4 A
  let B := ((1 / 2 : ℝ) : ℂ) • (A - Aᴴ)
  let K := (-Complex.I) • B
  let P := H ^ 2 + K ^ 2
  let Q := Complex.I • (H * K - K * H)
  have hH : H.IsHermitian := hermitianPart4_isHermitian A
  have hB : Bᴴ = -B := by
    simp only [B, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, ← smul_neg, neg_sub]
  have hK : K.IsHermitian := by
    change ((-Complex.I) • B)ᴴ = (-Complex.I) • B
    rw [Matrix.conjTranspose_smul, hB, Complex.star_def, map_neg, Complex.conj_I,
      neg_neg, smul_neg, neg_smul]
  have hQ : Q.IsHermitian := by
    change (Complex.I • (H * K - K * H))ᴴ = Complex.I • (H * K - K * H)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hH.eq, hK.eq, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]
  have hIK : Complex.I • K = B := by
    simp only [K, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hA : A = H + Complex.I • K := by
    rw [hIK]
    simp only [H, B, hermitianPart4]
    push_cast
    module
  have hAstar : Aᴴ = H - Complex.I • K := by
    rw [hA, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, hK.eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hLeft : Aᴴ * A = P + Q := by
    calc
      Aᴴ * A = (H - Complex.I • K) * (H + Complex.I • K) := congrArg₂ (· * ·) hAstar hA
      _ = P + Q := by
        simp only [P, Q, pow_two, sub_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul, Complex.I_mul_I, neg_one_smul, smul_sub]
        abel
  have hRight : A * Aᴴ = P - Q := by
    calc
      A * Aᴴ = (H + Complex.I • K) * (H - Complex.I • K) := congrArg₂ (· * ·) hA hAstar
      _ = P - Q := by
        simp only [P, Q, pow_two, add_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul, Complex.I_mul_I, neg_one_smul, smul_sub]
        abel
  change schatten6Pow H ≤ schatten6Pow A
  rw [schatten6Pow_of_hermitian hH]
  change traceRe (H ^ 6) ≤ traceRe ((Aᴴ * A) ^ 3)
  have hMean : traceRe ((Aᴴ * A) ^ 3) =
      traceRe (P ^ 3) + 3 * traceRe (P * Q ^ 2) := by
    rw [← trace_cube_average, ← hLeft, ← hRight, trace_gram_reverse]
    ring
  rw [hMean]
  dsimp only [P]
  rw [trace_gram_cubic_terms hH hK hQ]
  linarith [frobenius_nonneg (H ^ 2 * K), frobenius_nonneg (H * K ^ 2),
    frobenius_nonneg (K ^ 3), frobenius_nonneg (H * Q), frobenius_nonneg (K * Q)]

/-- The Hermitian part fixes Hermitian matrices and decreases both Schatten costs. -/
theorem hermitianPart4_properties (A B : Matrix4) :
    (hermitianPart4 A).IsHermitian ∧
    hermitianPart4 (A - B) = hermitianPart4 A - hermitianPart4 B ∧
    (A.IsHermitian → hermitianPart4 A = A) ∧
    schatten4Pow (hermitianPart4 A) ≤ schatten4Pow A ∧
    schatten6Pow (hermitianPart4 A) ≤ schatten6Pow A :=
  ⟨hermitianPart4_isHermitian A, hermitianPart4_sub A B, hermitianPart4_of_hermitian,
    schatten4Pow_hermitianPart_le A, schatten6Pow_hermitianPart_le A⟩

private theorem frobenius_sextic_terms {A Z : Matrix4} (hA : A.IsHermitian)
    (hZ : Z.IsHermitian) :
    frobeniusSq4 (A ^ 2 * Z + A * Z * A) + frobeniusSq4 (A ^ 2 * Z) =
      2 * traceRe (A ^ 4 * Z ^ 2) + 2 * traceRe (A ^ 3 * Z * A * Z) +
        traceRe (A ^ 2 * Z * A ^ 2 * Z) := by
  have h₁ : traceRe (Z * A ^ 4 * Z) = traceRe (A ^ 4 * Z ^ 2) := by
    rw [tr_cycle Z (A ^ 4) Z, ← pow_two Z, tr_comm (Z ^ 2) (A ^ 4)]
  have h₂ : traceRe (A * Z * A ^ 3 * Z) = traceRe (A ^ 3 * Z * A * Z) := by
    exact tr_swap_pairs A Z (A ^ 3) Z
  have h₃ : traceRe (Z * A ^ 3 * Z * A) = traceRe (A ^ 3 * Z * A * Z) := by
    exact (tr_cycle (Z * A ^ 3) Z A).trans
      ((congrArg (fun T => traceRe (T * Z)) (Matrix.mul_assoc A Z (A ^ 3)).symm).trans h₂)
  have h₄ : traceRe (A * Z * A ^ 2 * Z * A) = traceRe (A ^ 2 * Z * A ^ 2 * Z) := by
    rw [tr_cycle (A * Z * A ^ 2) Z A]
    congr 1
    noncomm_ring
  have h : (Z * A ^ 2 + A * Z * A) * (A ^ 2 * Z + A * Z * A) =
      Z * A ^ 4 * Z + Z * A ^ 3 * Z * A + A * Z * A ^ 3 * Z + A * Z * A ^ 2 * Z * A := by
    noncomm_ring
  rw [frobenius_mul (hA.pow 2) hZ, frobeniusSq4]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    (hA.pow 2).eq, hA.eq, hZ.eq, Matrix.mul_assoc A Z A]
  rw [← Matrix.mul_assoc A Z A, h]
  simp only [map_add, h₁, h₂, h₃, h₄, ← pow_mul]
  ring

open scoped Matrix.Norms.Operator

private noncomputable abbrev matrixAddCommGroup : AddCommGroup Matrix4 :=
  (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup Matrix4).toAddCommGroup

private noncomputable abbrev matrixRealModule : Module ℝ Matrix4 :=
  (Matrix.linftyOpNormedSpace : NormedSpace ℝ Matrix4).toModule

private noncomputable abbrev matrixTopology : TopologicalSpace Matrix4 :=
  let G : NormedAddCommGroup Matrix4 := Matrix.linftyOpNormedAddCommGroup
  G.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

attribute [local instance] matrixAddCommGroup matrixRealModule matrixTopology

private noncomputable def traceReCLM : Matrix4 →L[ℝ] ℝ :=
  traceRe.toContinuousLinearMap

private theorem traceRe_hasDerivAt {f : ℝ → Matrix4} {f' : Matrix4} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s => traceRe (f s)) (traceRe f') t :=
  HasFDerivAt.comp_hasDerivAt t traceReCLM.hasFDerivAt hf

private noncomputable def line (X Z : Matrix4) (s : ℝ) : Matrix4 := X - s • Z

private theorem line_hasDerivAt (X Z : Matrix4) (t : ℝ) :
    HasDerivAt (line X Z) (-Z) t := by
  have h := (hasDerivAt_const t X).sub ((hasDerivAt_id t).smul_const Z)
  change HasDerivAt (fun s : ℝ => X - s • Z) (0 - (1 : ℝ) • Z) t at h
  change HasDerivAt (fun s : ℝ => X - s • Z) (-Z) t
  exact h.congr_deriv (by simp only [one_smul, zero_sub])

private theorem trace_pow_derivative (X Z : Matrix4) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => traceRe ((line X Z s) ^ n))
      (-(n : ℝ) * traceRe ((line X Z t) ^ (n - 1) * Z)) t := by
  let A := line X Z t
  refine (traceRe_hasDerivAt ((line_hasDerivAt X Z t).fun_pow' n)).congr_deriv ?_
  change traceRe (∑ i ∈ Finset.range n, A ^ (n.pred - i) * (-Z) * A ^ i) =
    -(n : ℝ) * traceRe (A ^ (n - 1) * Z)
  rw [map_sum]
  have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
      traceRe (A ^ (n.pred - i) * (-Z) * A ^ i) = -traceRe (A ^ (n - 1) * Z) := by
    have hi' := Finset.mem_range.mp hi
    have he : i + (n.pred - i) = n - 1 := by
      rw [Nat.pred_eq_sub_one]
      omega
    rw [mul_neg, neg_mul, map_neg, tr_cycle, ← pow_add, he]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private theorem trace_five_terms (A Z : Matrix4) :
    traceRe ((∑ i ∈ Finset.range 5, A ^ (5 - 1 - i) * (-Z) * A ^ i) * Z) =
      -(2 * traceRe (A ^ 4 * Z ^ 2) + 2 * traceRe (A ^ 3 * Z * A * Z) +
        traceRe (A ^ 2 * Z * A ^ 2 * Z)) := by
  have h₀ : traceRe (A ^ 4 * Z * Z) = traceRe (A ^ 4 * Z ^ 2) := by
    rw [Matrix.mul_assoc, ← pow_two]
  have h₃ : traceRe (A * Z * A ^ 3 * Z) = traceRe (A ^ 3 * Z * A * Z) := by
    exact tr_swap_pairs A Z (A ^ 3) Z
  have h₄ : traceRe (Z * A ^ 4 * Z) = traceRe (A ^ 4 * Z ^ 2) := by
    rw [tr_cycle Z (A ^ 4) Z, ← pow_two Z, tr_comm (Z ^ 2) (A ^ 4)]
  have hsum : (∑ i ∈ Finset.range 5, A ^ (5 - 1 - i) * (-Z) * A ^ i) * Z =
      -(A ^ 4 * Z * Z) - (A ^ 3 * Z * A * Z) - (A ^ 2 * Z * A ^ 2 * Z) -
        (A * Z * A ^ 3 * Z) - (Z * A ^ 4 * Z) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, pow_one,
      mul_one, one_mul, zero_add]
    noncomm_ring
  rw [hsum]
  simp only [map_sub, map_neg, h₀, h₃, h₄]
  ring

private theorem trace_sextic_deriv2 (X Z : Matrix4) (t : ℝ) :
    let A := line X Z t
    HasDerivAt (deriv (fun s : ℝ => traceRe ((line X Z s) ^ 6)))
      (6 * (2 * traceRe (A ^ 4 * Z ^ 2) + 2 * traceRe (A ^ 3 * Z * A * Z) +
        traceRe (A ^ 2 * Z * A ^ 2 * Z))) t := by
  dsimp only
  let A := line X Z t
  have hfirst := funext (fun s => (trace_pow_derivative X Z 6 s).deriv)
  rw [hfirst]
  have h := (traceRe_hasDerivAt (((line_hasDerivAt X Z t).fun_pow' 5).mul_const Z)).const_mul (-6)
  change HasDerivAt (fun s => (-6 : ℝ) * traceRe (line X Z s ^ 5 * Z)) _ t at h
  change HasDerivAt (fun s => (-6 : ℝ) * traceRe (line X Z s ^ 5 * Z)) _ t
  refine h.congr_deriv ?_
  change (-6 : ℝ) * traceRe ((∑ i ∈ Finset.range 5, A ^ (5 - 1 - i) * (-Z) * A ^ i) * Z) = _
  rw [trace_five_terms]
  ring

private theorem line_isHermitian {X Z : Matrix4} (hX : X.IsHermitian) (hZ : Z.IsHermitian)
    (t : ℝ) : (line X Z t).IsHermitian := by
  change (X - (t : ℂ) • Z).IsHermitian
  exact hX.sub (hZ.smul (by simp [IsSelfAdjoint]))

/-- The second derivative is six times the sum of two squared Frobenius norms. -/
theorem hermitian_sextic_second_derivative {X Z : Matrix4}
    (hX : X.IsHermitian) (hZ : Z.IsHermitian) (t : ℝ) :
    deriv (deriv (fun s : ℝ => ((X - (s : ℂ) • Z) ^ 6).trace.re)) t =
      6 * (frobeniusSq4 ((X - (t : ℂ) • Z) ^ 2 * Z +
        (X - (t : ℂ) • Z) * Z * (X - (t : ℂ) • Z)) +
        frobeniusSq4 ((X - (t : ℂ) • Z) ^ 2 * Z)) := by
  change deriv (deriv (fun s : ℝ => traceRe ((line X Z s) ^ 6))) t =
    6 * (frobeniusSq4 ((line X Z t) ^ 2 * Z + line X Z t * Z * line X Z t) +
      frobeniusSq4 ((line X Z t) ^ 2 * Z))
  rw [frobenius_sextic_terms (line_isHermitian hX hZ t) hZ]
  exact (trace_sextic_deriv2 X Z t).deriv

/-- A Hermitian sextic trace lies above its first-order expansion. -/
theorem hermitian_sextic_tangent {X Z : Matrix4}
    (hX : X.IsHermitian) (hZ : Z.IsHermitian) :
    (X ^ 6).trace.re - 6 * (X ^ 5 * Z).trace.re ≤ ((X - Z) ^ 6).trace.re := by
  let f := fun s : ℝ => ((X - (s : ℂ) • Z) ^ 6).trace.re
  have hd (s : ℝ) : HasDerivAt f (-(6 : ℝ) * traceRe (line X Z s ^ 5 * Z)) s :=
    trace_pow_derivative X Z 6 s
  have hc : ConvexOn ℝ Set.univ f :=
    convexOn_univ_of_deriv2_nonneg (fun s => (hd s).differentiableAt)
      (fun s => (trace_sextic_deriv2 X Z s).differentiableAt) (by
      intro s
      change 0 ≤ deriv (deriv f) s
      rw [hermitian_sextic_second_derivative hX hZ]
      exact mul_nonneg (by norm_num) (add_nonneg (frobenius_nonneg _) (frobenius_nonneg _)))
  have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one (hd 0)
  change _ ≤ slope f 0 1 at hs
  simp [slope_def_field, f, line, traceRe] at hs
  linarith

end SimpleGraph.CubicQuarticJung

