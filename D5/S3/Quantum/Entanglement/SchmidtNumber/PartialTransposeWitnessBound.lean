/- GID: D5/S3/Quantum/Entanglement/SchmidtNumber/PartialTransposeWitnessBound
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/SchmidtNumber/PartialTransposeWitnessBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Schmidt-number bounds for witnesses with two-sided partial-transpose order bounds. -/

/-
proof_shape: content
escape_witness: two-sided partial-transpose bounds control Schmidt-number expectations
admission_basis: escape-witness
-/

import D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteEAM
import D5.S3.Quantum.Matrix.PartialTransposeTrace
import D5.S3.Quantum.Classicalization.XuImaiGuhneSimultaneousUnboundedness
import D5.S3.Quantum.Entanglement.PermutationCriteria.BellBlocks

/-!
The partial transpose of a pure projector factors through its coefficient
matrix and the swap permutation. Its trace norm bounds the negative mass in
the Jordan decomposition, which gives a witness estimate for finite mixtures.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace D5.S3.Quantum.Entanglement.SchmidtNumber.PartialTransposeWitnessBound

open TavakoliMorelliIncompleteEAM (BipartiteOp Op SchmidtNumberLE coeff ket_dot_self proj
  proj_eq_outer)
open D5.S3.Quantum.Entanglement.PermutationCriteria.NormInvariance
  (traceNorm_conjTranspose traceNorm_two_isometries)
open D5.S3.Quantum.Dynamics.KickedIsingNegativityRefutation (partialTranspose)
open D5.S3.Quantum.Matrix.PartialTransposeTrace (partial_transpose_trace_duality)
open D5.S3.Quantum.Foundation.FiniteTraceDistance
  (traceNorm traceNorm_of_posSemidef trace_norm_jordan_mass)

-- Reuse the frozen declarations without changing their compiled names.
open D5.S3.Quantum.Classicalization.XuImaiGuhneSimultaneousUnboundedness

open private Toolkit.pure_partialTranspose_norm
  from D5.S3.Quantum.Classicalization.XuImaiGuhneSimultaneousUnboundedness
open private TavakoliMorelliIncompleteEAM.exists_normalized_svd
  TavakoliMorelliIncompleteEAM.sum_sq_le_of_support_card
  from D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteEAM

private theorem pure_partialTranspose_traceNorm_le_rank {d : ℕ} (u : Ket (Fin d × Fin d)) :
    traceNorm (partialTranspose (proj u)) ≤ ((coeff u).rank : ℝ) := by
  classical
  obtain ⟨U, V, s, hs, hUV, hunit, hcard⟩ :=
    TavakoliMorelliIncompleteEAM.exists_normalized_svd u le_rfl
  let D : Op d := diagonal (fun i => (s i : ℂ))
  have hD : D.PosSemidef := PosSemidef.diagonal (fun i => by
    change (0 : ℂ) ≤ (s i : ℂ)
    exact_mod_cast hs i)
  have hnormD : traceNorm D = ∑ i, s i := by
    have h := congrArg Complex.re (traceNorm_of_posSemidef hD)
    change traceNorm D = D.trace.re at h
    simpa only [D, trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re] using h
  have hnorm : traceNorm (coeff u) = ∑ i, s i := by
    rw [hUV]
    exact (traceNorm_two_isometries D U.val V.val
      (Unitary.star_mul_self_of_mem U.prop)
      (Unitary.star_mul_self_of_mem V.prop)).trans hnormD
  have hpt : traceNorm (partialTranspose (proj u)) =
      traceNorm (coeff u)ᴴ * traceNorm (coeff u) := by
    rw [proj_eq_outer]
    exact Toolkit.pure_partialTranspose_norm (coeff u)
  rw [hpt, traceNorm_conjTranspose, hnorm, ← pow_two]
  exact TavakoliMorelliIncompleteEAM.sum_sq_le_of_support_card s hunit hcard

private theorem trace_interval_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X M : Matrix ι ι ℂ) (hX : X.IsHermitian) (ht : X.trace.re = 1)
    {a b r : ℝ} (hab : a ≤ b) (hlo : (a : ℂ) • (1 : Matrix ι ι ℂ) ≤ M)
    (hhi : M ≤ (b : ℂ) • (1 : Matrix ι ι ℂ)) (hnorm : traceNorm X ≤ r) :
    (M * X).trace.re ≤ b + (b - a) * (r - 1) / 2 := by
  let P : Matrix ι ι ℂ := posPart X
  let N : Matrix ι ι ℂ := negPart X
  have hsplit : P - N = X := CFC.posPart_sub_negPart X hX
  have hP : P.PosSemidef := (CFC.posPart_nonneg X).posSemidef
  have hN : N.PosSemidef := (CFC.negPart_nonneg X).posSemidef
  have hp := RHLinalg.trace_mul_nonneg_of_posSemidef (Matrix.le_iff.mp hhi) hP
  have hn := RHLinalg.trace_mul_nonneg_of_posSemidef (Matrix.le_iff.mp hlo) hN
  change 0 ≤ (((b : ℂ) • (1 : Matrix ι ι ℂ) - M) * P).trace.re at hp
  change 0 ≤ ((M - (a : ℂ) • (1 : Matrix ι ι ℂ)) * N).trace.re at hn
  simp only [sub_mul, Matrix.smul_mul, one_mul, trace_sub, trace_smul, Complex.sub_re,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hp hn
  have hmass : P.trace.re + N.trace.re ≤ r :=
    (trace_norm_jordan_mass X hX).symm.le.trans hnorm
  have htrace : P.trace.re - N.trace.re = 1 := by
    rw [← Complex.sub_re, ← trace_sub, hsplit, ht]
  have hneg : N.trace.re ≤ (r - 1) / 2 := by linarith
  calc
    (M * X).trace.re = (M * P).trace.re - (M * N).trace.re := by
      rw [← hsplit, mul_sub, trace_sub, Complex.sub_re]
    _ ≤ b * P.trace.re - a * N.trace.re := by linarith
    _ = b + (b - a) * N.trace.re := by nlinarith [congrArg (b * ·) htrace]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hneg (sub_nonneg.mpr hab)
      linarith

private theorem pure_witness_bound {d r : ℕ} (u : Ket (Fin d × Fin d))
    (hr : (coeff u).rank ≤ r) (W : BipartiteOp d) {a b : ℝ} (hab : a ≤ b)
    (hlo : (a : ℂ) • (1 : BipartiteOp d) ≤ partialTranspose W)
    (hhi : partialTranspose W ≤ (b : ℂ) • (1 : BipartiteOp d)) :
    (proj u * W).trace.re ≤ b + (b - a) * ((r : ℝ) - 1) / 2 := by
  let X := partialTranspose (proj u)
  have hX : X.IsHermitian := by
    ext ⟨i, j⟩ ⟨k, l⟩
    exact (MState.Hermitian (MState.pure u)).apply (i, l) (k, j)
  have ht : X.trace.re = 1 := by
    have h : X.trace = (proj u).trace := rfl
    rw [h, proj_eq_outer, trace_vecMulVec, dotProduct_comm, ket_dot_self, Complex.one_re]
  have heq : (proj u * W).trace = (partialTranspose W * X).trace := by
    calc
      _ = star u.vec ⬝ᵥ (W *ᵥ u.vec) := by
        rw [trace_mul_comm, proj_eq_outer, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      _ = _ := by
        have h := partial_transpose_trace_duality (partialTranspose W) u.vec
        have hii : partialTranspose (partialTranspose W) = W := by
          ext ⟨i, j⟩ ⟨k, l⟩
          rfl
        rw [hii, ← proj_eq_outer] at h
        exact h
  rw [heq]
  exact trace_interval_le X _ hX ht hab hlo hhi
    ((pure_partialTranspose_traceNorm_le_rank u).trans (by exact_mod_cast hr))

/-- A two-sided Loewner bound on the partial transpose controls the witness
expectation on all finite mixtures with Schmidt number at most `r`. -/
theorem schmidtNumberLE_partialTranspose_witness_bound {d r : ℕ}
    (ρ W : BipartiteOp d) (hρ : SchmidtNumberLE ρ r) {a b : ℝ} (hab : a ≤ b)
    (hlo : (a : ℂ) • (1 : BipartiteOp d) ≤ partialTranspose W)
    (hhi : partialTranspose W ≤ (b : ℂ) • (1 : BipartiteOp d)) :
    (ρ * W).trace.re ≤ b + (b - a) * ((r : ℝ) - 1) / 2 := by
  classical
  obtain ⟨N, p, u, hp, hsum, hr, rfl⟩ := hρ
  simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, Complex.re_sum,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ ≤ ∑ k : Fin N, p k * (b + (b - a) * ((r : ℝ) - 1) / 2) :=
      Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (pure_witness_bound (u k) (hr k) W hab hlo hhi) (hp k))
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

end D5.S3.Quantum.Entanglement.SchmidtNumber.PartialTransposeWitnessBound
