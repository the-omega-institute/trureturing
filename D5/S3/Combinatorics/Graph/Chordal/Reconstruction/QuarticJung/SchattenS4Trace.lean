/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Elementary trace estimates for fourth-power Schatten distances. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! # Fourth-power Schatten distance and Hermitian centers -/

namespace SimpleGraph.QuarticJung

open Matrix Complex
open scoped BigOperators

abbrev Matrix6 := Matrix (Fin 6) (Fin 6) ℂ

/-- The fourth power of the Schatten-4 norm, with unnormalized trace. -/
noncomputable def schatten4Pow (A : Matrix6) : ℝ :=
  (((Aᴴ * A) ^ 2).trace).re

private noncomputable def traceRe : Matrix6 →+ ℝ :=
  Complex.reAddGroupHom.comp (Matrix.traceAddMonoidHom (Fin 6) ℂ)

private theorem tr_smul (r : ℝ) (A : Matrix6) :
    traceRe ((r : ℂ) • A) = r * traceRe A := by
  change (Matrix.trace ((r : ℂ) • A)).re = r * (Matrix.trace A).re
  simp [Matrix.trace_smul, Complex.mul_re]

private theorem tr_comm (A B : Matrix6) :
    traceRe (A * B) = traceRe (B * A) :=
  congrArg Complex.re (Matrix.trace_mul_comm A B)

private theorem tr_cycle (A B C : Matrix6) :
    traceRe (A * B * C) = traceRe (C * A * B) :=
  congrArg Complex.re (Matrix.trace_mul_cycle A B C)

/-- The squared Frobenius norm, written as the trace of the Gram matrix. -/
noncomputable def frobeniusSq (A : Matrix6) : ℝ :=
  traceRe (Aᴴ * A)

private theorem frobenius_nonneg (A : Matrix6) : 0 ≤ frobeniusSq A := by
  change 0 ≤ (Matrix.trace (Aᴴ * A)).re
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Complex.re_sum, Matrix.conjTranspose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    simpa only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using
      sq_nonneg ‖A j i‖

private theorem tr_sq_nonneg {A : Matrix6} (hA : A.IsHermitian) :
    0 ≤ traceRe (A ^ 2) := by
  simpa only [frobeniusSq, hA.eq, pow_two] using frobenius_nonneg A

/-- Every fourth-power Schatten cost is nonnegative. -/
private theorem schatten4Pow_nonneg (A : Matrix6) : 0 ≤ schatten4Pow A :=
  tr_sq_nonneg (Matrix.isHermitian_conjTranspose_mul_self A)

/-- On a Hermitian matrix the cost is the real trace of its fourth power. -/
private theorem schatten4Pow_of_hermitian {A : Matrix6} (hA : A.IsHermitian) :
    schatten4Pow A = (A ^ 4).trace.re := by
  unfold schatten4Pow
  rw [hA.eq, ← pow_two, ← pow_mul]

/-- Fourth-power Schatten cost is nonnegative and simplifies on Hermitian matrices. -/
theorem schatten4Pow_properties (A : Matrix6) :
    0 ≤ schatten4Pow A ∧ (A.IsHermitian → schatten4Pow A = (A ^ 4).trace.re) :=
  ⟨schatten4Pow_nonneg A, schatten4Pow_of_hermitian⟩

/-- The Hermitian part of a complex matrix. -/
noncomputable def hermitianPart (A : Matrix6) : Matrix6 :=
  ((1 / 2 : ℝ) : ℂ) • (A + Aᴴ)

private theorem hermitianPart_isHermitian (A : Matrix6) : (hermitianPart A).IsHermitian := by
  simp only [hermitianPart, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, Complex.star_def,
    Complex.conj_ofReal, add_comm]

private theorem hermitianPart_sub (A B : Matrix6) :
    hermitianPart (A - B) = hermitianPart A - hermitianPart B := by
  unfold hermitianPart
  rw [Matrix.conjTranspose_sub, ← smul_sub]
  congr 1
  abel

private theorem hermitianPart_of_hermitian {A : Matrix6} (hA : A.IsHermitian) :
    hermitianPart A = A := by
  unfold hermitianPart
  rw [hA.eq, ← two_smul ℂ A, smul_smul]
  norm_num

private theorem gram_mixed_nonneg (H K : Matrix6) :
    0 ≤ traceRe ((Hᴴ * H) * (Kᴴ * K)) := by
  have h := frobenius_nonneg (H * Kᴴ)
  simp only [frobeniusSq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  calc
    0 ≤ traceRe ((K * Hᴴ) * (H * Kᴴ)) := h
    _ = traceRe ((Hᴴ * H) * (Kᴴ * K)) := by
      simpa only [Matrix.mul_assoc] using tr_comm K (Hᴴ * (H * Kᴴ))

private theorem gram_square_lower (H K : Matrix6) :
    traceRe ((Hᴴ * H) ^ 2) ≤ traceRe ((Hᴴ * H + Kᴴ * K) ^ 2) := by
  rw [pow_two (Hᴴ * H + Kᴴ * K), add_mul, mul_add, mul_add]
  simp only [map_add]
  rw [tr_comm (Kᴴ * K) (Hᴴ * H), ← pow_two, ← pow_two]
  have hK : 0 ≤ traceRe ((Kᴴ * K) ^ 2) := schatten4Pow_nonneg K
  linarith [gram_mixed_nonneg H K]

private theorem trace_gram_reverse (A : Matrix6) :
    traceRe ((A * Aᴴ) ^ 2) = traceRe ((Aᴴ * A) ^ 2) := by
  simpa only [pow_two, Matrix.mul_assoc] using tr_comm A (Aᴴ * A * Aᴴ)

private theorem gram_midpoint_upper (A : Matrix6) :
    traceRe ((((1 / 2 : ℝ) : ℂ) • (Aᴴ * A + A * Aᴴ)) ^ 2) ≤ traceRe ((Aᴴ * A) ^ 2) := by
  let G := Aᴴ * A
  let J := A * Aᴴ
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hJ : J.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
  have hnorm : traceRe (J ^ 2) = traceRe (G ^ 2) := trace_gram_reverse A
  have hdiff := tr_sq_nonneg (hG.sub hJ)
  rw [pow_two (G - J), sub_mul, mul_sub, mul_sub] at hdiff
  simp only [map_sub, ← pow_two G, ← pow_two J, tr_comm J G, hnorm] at hdiff
  change traceRe ((((1 / 2 : ℝ) : ℂ) • (G + J)) ^ 2) ≤ traceRe (G ^ 2)
  rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, tr_smul,
    add_mul, mul_add, mul_add]
  simp only [map_add, ← pow_two G, ← pow_two J, tr_comm J G, hnorm]
  linarith

/-- Projection onto the Hermitian part decreases fourth-power Schatten cost. -/
private theorem schatten4Pow_hermitianPart_le (A : Matrix6) :
    schatten4Pow (hermitianPart A) ≤ schatten4Pow A := by
  let H := hermitianPart A
  let K := ((1 / 2 : ℝ) : ℂ) • (A - Aᴴ)
  have hsum : Hᴴ * H + Kᴴ * K =
      ((1 / 2 : ℝ) : ℂ) • (Aᴴ * A + A * Aᴴ) := by
    simp only [H, K, hermitianPart, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub]
    module
  change traceRe ((Hᴴ * H) ^ 2) ≤ traceRe ((Aᴴ * A) ^ 2)
  exact (gram_square_lower H K).trans (hsum ▸ gram_midpoint_upper A)

/-- The Hermitian part is a contractive real-linear projection on differences. -/
theorem hermitianPart_properties (A B : Matrix6) :
    (hermitianPart A).IsHermitian ∧
    hermitianPart (A - B) = hermitianPart A - hermitianPart B ∧
    (A.IsHermitian → hermitianPart A = A) ∧
    schatten4Pow ((1 / 2 : ℂ) • (A + Aᴴ)) ≤ schatten4Pow A := by
  refine ⟨hermitianPart_isHermitian A, hermitianPart_sub A B, hermitianPart_of_hermitian, ?_⟩
  simpa [hermitianPart] using schatten4Pow_hermitianPart_le A

private theorem tr_quartic_sub (A B : Matrix6) :
    traceRe ((A - B) ^ 4) =
      traceRe (A ^ 4) - 4 * traceRe (A ^ 3 * B) +
      (4 * traceRe (A ^ 2 * B ^ 2) + 2 * traceRe (A * B * A * B)) -
      4 * traceRe (A * B ^ 3) + traceRe (B ^ 4) := by
  have h₁ : traceRe (A ^ 2 * B * A) = traceRe (A ^ 3 * B) := by
    rw [tr_cycle, ← pow_succ' A 2]
  have h₂ : traceRe (A * B * A ^ 2) = traceRe (A ^ 3 * B) := by
    rw [tr_cycle, ← pow_succ A 2]
  have h₃ : traceRe (A * B ^ 2 * A) = traceRe (A ^ 2 * B ^ 2) := by
    rw [tr_cycle, ← pow_two]
  have h₄ : traceRe (B * A ^ 2 * B) = traceRe (A ^ 2 * B ^ 2) := by
    rw [tr_cycle, ← pow_two, tr_comm]
  have h₅ : traceRe (B * A * B * A) = traceRe (A * B * A * B) := by
    simpa only [Matrix.mul_assoc] using tr_comm (B * A * B) A
  have h₆ : traceRe (B * A * B ^ 2) = traceRe (A * B ^ 3) := by
    rw [tr_cycle, ← pow_succ B 2, tr_comm]
  have h₇ : traceRe (B ^ 2 * A * B) = traceRe (A * B ^ 3) := by
    rw [tr_cycle, ← pow_succ' B 2, tr_comm]
  have he : (A - B) ^ 4 = A ^ 4 - (A ^ 3 * B + A ^ 2 * B * A + A * B * A ^ 2 + B * A ^ 3) +
      (A ^ 2 * B ^ 2 + A * B * A * B + A * B ^ 2 * A +
        B * A ^ 2 * B + B * A * B * A + B ^ 2 * A ^ 2) -
      (A * B ^ 3 + B * A * B ^ 2 + B ^ 2 * A * B + B ^ 3 * A) + B ^ 4 := by
    noncomm_ring
  rw [he]
  simp only [map_add, map_sub, h₁, h₂, h₃, h₄, h₅, h₆, h₇, tr_comm B (A ^ 3),
    tr_comm (B ^ 2) (A ^ 2), tr_comm (B ^ 3) A]
  ring

private theorem tr_quartic_polynomial (A Z : Matrix6) (t : ℝ) :
    traceRe ((A - (t : ℂ) • Z) ^ 4) =
      traceRe (A ^ 4) - (4 * traceRe (A ^ 3 * Z)) * t +
      (4 * traceRe (A ^ 2 * Z ^ 2) + 2 * traceRe (A * Z * A * Z)) * t ^ 2 -
      (4 * traceRe (A * Z ^ 3)) * t ^ 3 + traceRe (Z ^ 4) * t ^ 4 := by
  rw [tr_quartic_sub]
  simp only [smul_pow, Matrix.mul_smul, Matrix.smul_mul, ← Complex.ofReal_pow,
    tr_smul]
  ring

private theorem trace_quartic_deriv (A Z : Matrix6) (t : ℝ) :
    HasDerivAt (fun s : ℝ => traceRe ((A - (s : ℂ) • Z) ^ 4))
      (-(4 * traceRe (A ^ 3 * Z)) +
        (4 * traceRe (A ^ 2 * Z ^ 2) + 2 * traceRe (A * Z * A * Z)) * (2 * t) -
        (4 * traceRe (A * Z ^ 3)) * (3 * t ^ 2) + traceRe (Z ^ 4) * (4 * t ^ 3)) t := by
  simp_rw [tr_quartic_polynomial]
  have h₀ := hasDerivAt_const t (traceRe (A ^ 4))
  have h₁ := (hasDerivAt_id t).const_mul (4 * traceRe (A ^ 3 * Z))
  have h₂ := ((hasDerivAt_id t).pow 2).const_mul
    (4 * traceRe (A ^ 2 * Z ^ 2) + 2 * traceRe (A * Z * A * Z))
  have h₃ := ((hasDerivAt_id t).pow 3).const_mul (4 * traceRe (A * Z ^ 3))
  have h₄ := ((hasDerivAt_id t).pow 4).const_mul (traceRe (Z ^ 4))
  norm_num at h₁ h₂ h₃ h₄
  simpa only [Pi.add_def, Pi.sub_def, id_eq, mul_one, zero_sub] using
    ((((h₀.sub h₁).add h₂).sub h₃).add h₄)

private theorem trace_quartic_deriv2_zero (A Z : Matrix6) :
    HasDerivAt (deriv (fun s : ℝ => traceRe ((A - (s : ℂ) • Z) ^ 4)))
      ((4 * traceRe (A ^ 2 * Z ^ 2) + 2 * traceRe (A * Z * A * Z)) * 2) 0 := by
  have hd := funext (fun t => (trace_quartic_deriv A Z t).deriv)
  rw [hd]
  simp only [← mul_assoc]
  have h₁ := hasDerivAt_const (0 : ℝ) (-(4 * traceRe (A ^ 3 * Z)))
  have h₂ := (hasDerivAt_id (0 : ℝ)).const_mul
    ((4 * traceRe (A ^ 2 * Z ^ 2) + 2 * traceRe (A * Z * A * Z)) * 2)
  have h₃ := ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul ((4 * traceRe (A * Z ^ 3)) * 3)
  have h₄ := ((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (traceRe (Z ^ 4) * 4)
  simpa [Pi.add_def, Pi.sub_def] using (((h₁.add h₂).sub h₃).add h₄)

private theorem frobenius_mul {A Z : Matrix6} (hA : A.IsHermitian) (hZ : Z.IsHermitian) :
    frobeniusSq (A * Z) = traceRe (A ^ 2 * Z ^ 2) := by
  simp only [frobeniusSq, Matrix.conjTranspose_mul, hA.eq, hZ.eq, pow_two]
  simpa only [Matrix.mul_assoc] using tr_comm Z (A * A * Z)

private theorem frobenius_anticommutator {A Z : Matrix6} (hA : A.IsHermitian) (hZ : Z.IsHermitian) :
    frobeniusSq (A * Z + Z * A) =
      2 * traceRe (A ^ 2 * Z ^ 2) + 2 * traceRe (A * Z * A * Z) := by
  have h₁ : traceRe (A * Z ^ 2 * A) = traceRe (A ^ 2 * Z ^ 2) := by
    rw [tr_cycle, ← pow_two]
  have h₂ : traceRe (Z * A ^ 2 * Z) = traceRe (A ^ 2 * Z ^ 2) := by
    rw [tr_cycle, ← pow_two, tr_comm]
  have h₃ : traceRe (Z * A * Z * A) = traceRe (A * Z * A * Z) := by
    simpa only [Matrix.mul_assoc] using tr_comm (Z * A * Z) A
  have h :
      (Z * A + A * Z) * (A * Z + Z * A) =
        Z * A ^ 2 * Z + Z * A * Z * A + A * Z * A * Z + A * Z ^ 2 * A := by
    noncomm_ring
  simp only [frobeniusSq, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hA.eq, hZ.eq,
    h, map_add, h₁, h₂, h₃]
  ring

private theorem trace_quartic_deriv2 {X Z : Matrix6} (hX : X.IsHermitian)
    (hZ : Z.IsHermitian) (t : ℝ) :
    let A := X - (t : ℂ) • Z
    HasDerivAt (deriv (fun s : ℝ => traceRe ((X - (s : ℂ) • Z) ^ 4)))
      (4 * (frobeniusSq (A * Z) + 1 / 2 * frobeniusSq (A * Z + Z * A))) t := by
  dsimp only
  let A := X - (t : ℂ) • Z
  have hA : A.IsHermitian := hX.sub (hZ.smul (by simp [IsSelfAdjoint]))
  have he (s : ℝ) : X - (s : ℂ) • Z = A - ((s - t : ℝ) : ℂ) • Z := by
    dsimp only [A]
    rw [Complex.ofReal_sub, sub_smul]
    abel
  have hshift : (fun s : ℝ => traceRe ((X - (s : ℂ) • Z) ^ 4)) =
      fun s : ℝ => traceRe ((A - ((s - t : ℝ) : ℂ) • Z) ^ 4) := by
    funext s
    rw [he s]
  let g := fun s : ℝ => s - t
  have hg : HasDerivAt g 1 t := (hasDerivAt_id t).sub_const t
  have hbase := trace_quartic_deriv2_zero A Z
  have hzero : g t = 0 := sub_self t
  have h := (hzero.symm ▸ hbase).comp t hg
  have hderivShift :
      deriv (fun s : ℝ => traceRe ((A - ((s - t : ℝ) : ℂ) • Z) ^ 4)) =
        fun s : ℝ => deriv (fun u : ℝ => traceRe ((A - (u : ℂ) • Z) ^ 4)) (s - t) :=
    funext (fun s => deriv_comp_sub_const
      (fun u : ℝ => traceRe ((A - (u : ℂ) • Z) ^ 4)) t s)
  rw [hshift, hderivShift]
  change HasDerivAt _ (4 * (frobeniusSq (A * Z) + 1 / 2 * frobeniusSq (A * Z + Z * A))) t
  rw [frobenius_mul hA hZ, frobenius_anticommutator hA hZ]
  simp only [mul_one, Function.comp_def, g] at h
  convert h using 1
  ring

/-- The second derivative of a Hermitian quartic trace is a sum of squared Frobenius norms. -/
theorem hermitian_quartic_second_derivative {X Z : Matrix6}
    (hX : X.IsHermitian) (hZ : Z.IsHermitian) (t : ℝ) :
    deriv (deriv (fun s : ℝ => ((X - (s : ℂ) • Z) ^ 4).trace.re)) t =
      4 * (frobeniusSq ((X - (t : ℂ) • Z) * Z) +
        1 / 2 * frobeniusSq ((X - (t : ℂ) • Z) * Z + Z * (X - (t : ℂ) • Z))) :=
  (trace_quartic_deriv2 hX hZ t).deriv

/-- A Hermitian quartic trace lies above its first-order expansion. -/
theorem hermitian_quartic_tangent {X Z : Matrix6}
    (hX : X.IsHermitian) (hZ : Z.IsHermitian) :
    ((X ^ 4).trace).re - 4 * ((X ^ 3 * Z).trace).re ≤ ((X - Z) ^ 4).trace.re := by
  let f := fun s : ℝ => ((X - (s : ℂ) • Z) ^ 4).trace.re
  have hd : ∀ s, HasDerivAt f _ s := trace_quartic_deriv X Z
  have hc : ConvexOn ℝ Set.univ f :=
    convexOn_univ_of_deriv2_nonneg (fun s => (hd s).differentiableAt)
      (fun s => (trace_quartic_deriv2 hX hZ s).differentiableAt) (by
      intro s
      change 0 ≤ deriv (deriv f) s
      rw [hermitian_quartic_second_derivative hX hZ]
      exact mul_nonneg (by norm_num)
        (add_nonneg (frobenius_nonneg _) (mul_nonneg (by norm_num) (frobenius_nonneg _))))
  have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one (hd 0)
  change _ ≤ slope f 0 1 at hs
  simp [slope_def_field, f, traceRe] at hs
  linarith

end SimpleGraph.QuarticJung
