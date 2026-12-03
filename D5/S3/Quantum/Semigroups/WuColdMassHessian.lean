/- GID: D5/S3/Quantum/Semigroups/WuColdMassHessian
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuColdMassHessian
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform weighted Hessian variation for the cubic mass logarithm. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Semigroups.WuRealResolventDifferentiation
import D5.S3.Weil.ZetaLinear.RankTrace
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation

/-! The mass logarithm in §3d of the uniform Gibbs neighborhood proof for
Wu (3.54), with the cubic mass in relative Gibbs coordinates. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Set
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

namespace WuColdMassHessian

open D5.S3.Quantum.Semigroups
open WuCubicOperatorBridge (Mat Occupation)
open WuUniformGibbsWeightedCubic (Q Block block M relativeRoot scaleEntry massForm massForm_eq cycleForm
  lowVisit edgeWeight cubic_cycle_exponents norm_block_le weighted_block_norm
  weightedSq weightedSq_nonneg)
open WuClosedResolventCycles (coldScalar resolventWord norm_trace_resolventWord_le)
open WuRepeatedMiddleCubic (alpha)
open private traceTerm trace_bound from D5.S3.Quantum.Semigroups.WuWeightedCubicForms
open private alpha_nonneg_le_quarter from D5.S3.Quantum.Semigroups.WuClosedResolventCycles
open private traceRe traceRe_apply cubicFirst cubicSecond cubicMixed hasDerivAt_affine
  hasDerivAt_cubic hasDerivAt_cubicFirst hasDerivAt_cubicSecond hasDerivAt_cubicMixed from
  D5.S3.Quantum.Semigroups.WuRealResolventDifferentiation

/-- The ordinary real trace of the cube of the physical sandwich. -/
def mass (t : ℝ) (H : Mat) : ℝ := ((M t (1 + H)) ^ 3).trace.re

def g (x : ℝ) : ℝ := x * Real.log (x / 2)

def massLog (t : ℝ) (H : Mat) : ℝ := g (mass t H)

/-- The second directional derivative in the real direction Y. -/
def massLogHessian (t : ℝ) (H Y : Mat) : ℝ :=
  deriv (deriv (fun y : ℝ => massLog t (H + y • Y))) 0

private theorem root_hermitian (t : ℝ) : (relativeRoot t).IsHermitian := by
  rw [Matrix.IsHermitian, relativeRoot, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  change star (scaleEntry t i.2 : ℂ) = (scaleEntry t i.2 : ℂ)
  simp

private theorem smul_one_mono {a b : ℝ} (h : a ≤ b) :
    a • (1 : Mat) ≤ b • (1 : Mat) := by
  rw [Matrix.le_iff, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
    Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ b • (1 : ℂ) - a • (1 : ℂ)
  rw [Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr h)

private theorem sandwich_order (t : ℝ) {H : Mat} (hH : H.IsHermitian)
    (hn : ‖H‖ ≤ 1 / 16) :
    (15 / 16 : ℝ) • M t 1 ≤ M t (1 + H) ∧
      M t (1 + H) ≤ (17 / 16 : ℝ) • M t 1 := by
  have hlo : (-(1 / 16 : ℝ)) • (1 : Mat) ≤ H :=
    (smul_one_mono (neg_le_neg hn)).trans (by
      simpa only [Algebra.algebraMap_eq_smul_one, neg_smul] using
        hH.isSelfAdjoint.neg_algebraMap_norm_le_self H)
  have hnorm : H ≤ ‖H‖ • (1 : Mat) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hH.isSelfAdjoint.le_algebraMap_norm_self H
  have hhi := hnorm.trans (smul_one_mono hn)
  have hshift (a : ℝ) : (1 : Mat) + a • (1 : Mat) = (1 + a) • (1 : Mat) := by
    rw [add_smul, one_smul]
  have hl : (15 / 16 : ℝ) • (1 : Mat) ≤ 1 + H := by
    simpa only [hshift, show (1 : ℝ) + -(1 / 16) = 15 / 16 by norm_num] using
      add_le_add (le_refl (1 : Mat)) hlo
  have hu : 1 + H ≤ (17 / 16 : ℝ) • (1 : Mat) := by
    simpa only [hshift, show (1 : ℝ) + 1 / 16 = 17 / 16 by norm_num] using
      add_le_add (le_refl (1 : Mat)) hhi
  constructor
  · simpa only [M, Matrix.mul_smul, Matrix.smul_mul] using
      (root_hermitian t).isSelfAdjoint.conjugate_le_conjugate hl
  · simpa only [M, Matrix.mul_smul, Matrix.smul_mul] using
      (root_hermitian t).isSelfAdjoint.conjugate_le_conjugate hu

/-- The trace of the cube is monotone on the positive semidefinite cone. -/
private theorem trace_cube_mono {A B : Mat} (hA : 0 ≤ A) (hAB : A ≤ B) :
    (A ^ 3).trace.re ≤ (B ^ 3).trace.re := by
  let D := B - A
  have hD : D.PosSemidef := Matrix.le_iff.mp hAB
  have hA' := Matrix.nonneg_iff_posSemidef.mp hA
  have h₁ : 0 ≤ (A ^ 2 * D).trace.re :=
    RHLinalg.trace_mul_nonneg_of_posSemidef (hA'.pow 2) hD
  have h₂ : 0 ≤ (A * D ^ 2).trace.re :=
    RHLinalg.trace_mul_nonneg_of_posSemidef hA' (hD.pow 2)
  have h₃ : 0 ≤ (D ^ 3).trace.re := (Complex.nonneg_iff.mp (hD.pow 3).trace_nonneg).1
  have hsum : A + D = B := by simp [D]
  have hexpand : (A + D) ^ 3 = A ^ 3 +
      (A * A * D + A * D * A + D * A * A) +
      (A * D * D + D * A * D + D * D * A) + D ^ 3 := by noncomm_ring
  have htrace : (B ^ 3).trace.re =
      (A ^ 3).trace.re + 3 * (A ^ 2 * D).trace.re + 3 * (A * D ^ 2).trace.re +
        (D ^ 3).trace.re := by
    rw [← hsum, hexpand]
    simp only [Matrix.trace_add, Complex.add_re, pow_two, ← mul_assoc,
      Matrix.trace_mul_cycle A D A, Matrix.trace_mul_cycle D A A,
      Matrix.trace_mul_cycle D A D, Matrix.trace_mul_cycle D D A]
    ring
  linarith

private def level (t : ℝ) (i : Q) : ℝ := if i = 0 then t else 1

private theorem base_eq {t : ℝ} (ht : 0 ≤ t) :
    M t (1 : Mat) = Matrix.diagonal (fun i : Occupation => (level t i.2 : ℂ)) := by
  rw [M, mul_one, relativeRoot, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i.2 = 0
  · simp only [scaleEntry, level, hi, if_true]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  · simp [scaleEntry, level, hi]

private theorem scaled_base_trace {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    ((a • M t (1 : Mat)) ^ 3).trace.re = a ^ 3 * (2 * (1 + t ^ 3)) := by
  have hdiag :
      (Matrix.diagonal (fun i : Occupation => (level t i.2 : ℂ))) ^ 3 =
        Matrix.diagonal (fun i : Occupation => (level t i.2 : ℂ) ^ 3) := by
    simp only [pow_three, Matrix.diagonal_mul_diagonal]
  rw [smul_pow, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, base_eq ht, hdiag,
    Matrix.trace_diagonal, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  norm_num [level] <;> ring <;> simp

/-- The physical cubic mass lies in the interval for the scalar log estimates. -/
theorem mass_mem_Icc {t : ℝ} (ht : 0 ≤ t) (ht32 : t ≤ 1 / 32)
    {H : Mat} (hH : H.IsHermitian) (hn : ‖H‖ ≤ 1 / 16) :
    mass t H ∈ Icc (1 : ℝ) 4 := by
  obtain ⟨hl, hu⟩ := sandwich_order t hH hn
  have hb : 0 ≤ (15 / 16 : ℝ) • M t (1 : Mat) := by
    rw [base_eq ht, ← Matrix.diagonal_smul, Matrix.nonneg_iff_posSemidef]
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ (15 / 16 : ℝ) • (level t i.2 : ℂ)
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    exact Complex.zero_le_real.mpr (mul_nonneg (by norm_num)
      (by unfold level; split <;> positivity))
  have hmin := trace_cube_mono hb hl
  have hmax := trace_cube_mono (hb.trans hl) hu
  rw [scaled_base_trace ht] at hmin hmax
  norm_num at hmin hmax
  have ht3 : t ^ 3 ≤ 1 / 32 := (pow_le_pow_of_le_one ht (by linarith : t ≤ 1)
    (by decide : 1 ≤ 3)).trans (by simpa using ht32)
  change 1 ≤ ((M t (1 + H)) ^ 3).trace.re ∧ ((M t (1 + H)) ^ 3).trace.re ≤ 4
  constructor <;> linarith [pow_nonneg ht 3]

private def first (t : ℝ) (H Y : Mat) : ℝ :=
  (cubicFirst (M t (1 + H)) (M t Y)).trace.re

private def second (t : ℝ) (H Y : Mat) : ℝ :=
  2 * (cubicSecond (M t (1 + H)) (M t Y)).trace.re

private def mixed (t : ℝ) (H K Y : Mat) : ℝ :=
  (cubicMixed (M t (1 + H)) (M t K) (M t Y)).trace.re

private def third (t : ℝ) (K Y : Mat) : ℝ :=
  2 * (cubicSecond (M t K) (M t Y)).trace.re

private theorem sandwich_line (t : ℝ) (H K : Mat) (x : ℝ) :
    HasDerivAt (fun u : ℝ => M t (1 + (H + u • K))) (M t K) x := by
  simpa only [← add_assoc, M, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul] using
    (hasDerivAt_affine (M t (1 + H)) (M t K) x)

private theorem mass_line (t : ℝ) (H K : Mat) (x : ℝ) :
    HasDerivAt (fun u : ℝ => mass t (H + u • K)) (first t (H + x • K) K) x :=
  (traceRe (ι := Occupation)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_cubic (sandwich_line t H K x))

private theorem first_line (t : ℝ) (H Y : Mat) (x : ℝ) :
    HasDerivAt (fun u : ℝ => first t (H + u • Y) Y) (second t (H + x • Y) Y) x := by
  simpa only [Function.comp_def, traceRe_apply, first, second, two_nsmul,
    Matrix.trace_add, Complex.add_re, two_mul] using
    ((traceRe (ι := Occupation)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_cubicFirst (sandwich_line t H Y x)))

private theorem mixed_line (t : ℝ) (H K Y : Mat) (x : ℝ) :
    HasDerivAt (fun u : ℝ => first t (H + u • K) Y) (mixed t (H + x • K) K Y) x :=
  (traceRe (ι := Occupation)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_cubicMixed (sandwich_line t H K x) (M t Y))

private theorem second_line (t : ℝ) (H K Y : Mat) (x : ℝ) :
    HasDerivAt (fun u : ℝ => second t (H + u • K) Y) (third t K Y) x :=
  ((traceRe (ι := Occupation)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_cubicSecond (sandwich_line t H K x) (M t Y))).const_mul 2

private theorem massForm_bound {t : ℝ} (A B C : Mat) {b : ℝ}
    (hA : ∀ i j k : Q,
      Real.sqrt t ^ (2 * (lowVisit i + lowVisit j + lowVisit k)) * ‖block A i j‖ ≤ b) :
    |massForm t A B C| ≤ 16 * b * ‖B‖ * ‖C‖ := by
  have hterm (i j k : Q) :
      |traceTerm t (2 * (lowVisit i + lowVisit j + lowVisit k)) i j j k k i
        1 1 A B C| ≤ 2 * b * ‖B‖ * ‖C‖ := by
    let s := Real.sqrt t ^ (2 * (lowVisit i + lowVisit j + lowVisit k))
    have hs : 0 ≤ s := pow_nonneg (Real.sqrt_nonneg _) _
    have hb : 0 ≤ b := (mul_nonneg hs (norm_nonneg _)).trans (hA i j k)
    have h := trace_bound (block A i j) (block B j k) (block C k i)
      (1 : Block) (1 : Block) (by simp) (by simp)
    dsimp only [s] at hs
    simp only [traceTerm, abs_mul, abs_of_nonneg hs]
    calc
      _ ≤ s * (2 * (‖block A i j‖ * ‖block B j k‖ * ‖block C k i‖)) :=
        mul_le_mul_of_nonneg_left h hs
      _ = 2 * (s * ‖block A i j‖) * ‖block B j k‖ * ‖block C k i‖ := by ring
      _ ≤ _ :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left (hA i j k) (by norm_num))
            (norm_block_le B j k) (norm_nonneg _) (mul_nonneg (by norm_num) hb))
          (norm_block_le C k i) (norm_nonneg _) (by positivity)
  simp only [massForm, cycleForm, one_mul]
  calc
    _ ≤ ∑ i : Q, ∑ j : Q, ∑ k : Q,
          |traceTerm t (2 * (lowVisit i + lowVisit j + lowVisit k)) i j j k k i
            1 1 A B C| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Q, ∑ _j : Q, ∑ _k : Q, 2 * b * ‖B‖ * ‖C‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => hterm i j k
    _ = _ := by simp only [Fin.sum_univ_two]; ring

private theorem massForm_unweighted {t : ℝ} (ht1 : t ≤ 1) (A B C : Mat) :
    |massForm t A B C| ≤ 16 * ‖A‖ * ‖B‖ * ‖C‖ := by
  apply massForm_bound
  intro i j k
  have hs : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
  calc
    _ ≤ 1 * ‖block A i j‖ := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (Real.sqrt_nonneg _) hs) (norm_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using norm_block_le A i j

private theorem massForm_one_mark {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (Y B C : Mat) :
    |massForm t Y B C| ≤ 16 * Real.sqrt (weightedSq t Y) * ‖B‖ * ‖C‖ := by
  apply massForm_bound
  intro i j k
  have hs : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
  have he := (cubic_cycle_exponents i j k).1
  have hle : edgeWeight i j ≤ 2 * (lowVisit i + lowVisit j + lowVisit k) := by omega
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hs hle) (norm_nonneg _)).trans
      (weighted_block_norm ht Y i j)

private theorem massForm_two_marks {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (A Y : Mat) :
    |massForm t A Y Y| ≤ 16 * ‖A‖ * weightedSq t Y := by
  let X : Fin 3 → Mat := ![A, Y, Y]
  have hidle : coldScalar (fun _ => (1 : ℂ)) = (1 : Mat) := Matrix.diagonal_one
  have hlist (f : Fin 3 → Mat) : List.ofFn f = [f 0, f 1, f 2] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] <;> rfl
  have hword : resolventWord t (fun _ => (1 : ℂ)) X = M t A * M t Y * M t Y := by
    simp [resolventWord, hidle, hlist, X, mul_assoc]
  have hX (k : Fin 3) (h₁ : k ≠ 1) (h₂ : k ≠ 2) : ‖X k‖ ≤ ‖A‖ := by
    fin_cases k
    · exact le_rfl
    · exact (h₁ rfl).elim
    · exact (h₂ rfl).elim
  have h := norm_trace_resolventWord_le (n := 2) (δ := ‖A‖) (ρ := 1)
    (by decide) ht ht1 (by norm_num) (fun _ => (1 : ℂ)) (by simp)
    X Y (a := 1) (b := 2) (by decide) (by rfl) (by rfl) hX
  rw [massForm_eq]
  rw [hword] at h
  exact (Complex.abs_re_le_norm _).trans (by norm_num at h ⊢; exact h)

private theorem first_eq (t : ℝ) (H Y : Mat) :
    first t H Y = 3 * massForm t Y (1 + H) (1 + H) := by
  let A := M t (1 + H)
  let B := M t Y
  simp only [first, cubicFirst, massForm_eq, Matrix.trace_add, Complex.add_re]
  change (B * A * A).trace.re + (A * B * A).trace.re + (A * A * B).trace.re =
    3 * (B * A * A).trace.re
  rw [Matrix.trace_mul_cycle A B A, Matrix.trace_mul_cycle A A B]
  ring

private theorem second_eq (t : ℝ) (H Y : Mat) :
    second t H Y = 6 * massForm t (1 + H) Y Y := by
  let A := M t (1 + H)
  let B := M t Y
  simp only [second, cubicSecond, massForm_eq, Matrix.trace_add, Complex.add_re]
  change 2 * ((B * B * A).trace.re + (B * A * B).trace.re + (A * B * B).trace.re) =
    6 * (A * B * B).trace.re
  rw [Matrix.trace_mul_cycle B A B, Matrix.trace_mul_cycle B B A]
  ring

private theorem mixed_eq (t : ℝ) (H K Y : Mat) :
    mixed t H K Y = 3 * (massForm t Y K (1 + H) + massForm t Y (1 + H) K) := by
  let A := M t (1 + H)
  let B := M t K
  let C := M t Y
  simp only [mixed, cubicMixed, massForm_eq, Matrix.trace_add, Complex.add_re]
  change (C * B * A).trace.re + (C * A * B).trace.re +
      ((B * C * A).trace.re + (A * C * B).trace.re) +
      ((B * A * C).trace.re + (A * B * C).trace.re) =
    3 * ((C * B * A).trace.re + (C * A * B).trace.re)
  rw [Matrix.trace_mul_cycle B C A, Matrix.trace_mul_cycle A C B,
    Matrix.trace_mul_cycle B A C, Matrix.trace_mul_cycle A B C]
  ring

private theorem third_eq (t : ℝ) (K Y : Mat) :
    third t K Y = 6 * massForm t K Y Y := by
  let A := M t K
  let B := M t Y
  simp only [third, cubicSecond, massForm_eq, Matrix.trace_add, Complex.add_re]
  change 2 * ((B * B * A).trace.re + (B * A * B).trace.re + (A * B * B).trace.re) =
    6 * (A * B * B).trace.re
  rw [Matrix.trace_mul_cycle B A B, Matrix.trace_mul_cycle B B A]
  ring

private theorem first_unweighted_le {t : ℝ} (ht1 : t ≤ 1)
    {H : Mat} (hX : ‖(1 : Mat) + H‖ ≤ 2) (K : Mat) :
    |first t H K| ≤ 192 * ‖K‖ := by
  rw [first_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  calc
    _ ≤ 3 * (16 * ‖K‖ * ‖(1 : Mat) + H‖ * ‖(1 : Mat) + H‖) :=
      mul_le_mul_of_nonneg_left (massForm_unweighted ht1 _ _ _) (by norm_num)
    _ ≤ 3 * (16 * ‖K‖ * 2 * 2) := by gcongr
    _ = _ := by ring

private theorem first_weighted_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {H : Mat} (hX : ‖(1 : Mat) + H‖ ≤ 2) (Y : Mat) :
    |first t H Y| ≤ 192 * Real.sqrt (weightedSq t Y) := by
  rw [first_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  calc
    _ ≤ 3 * (16 * Real.sqrt (weightedSq t Y) * ‖(1 : Mat) + H‖ * ‖(1 : Mat) + H‖) :=
      mul_le_mul_of_nonneg_left (massForm_one_mark ht ht1 _ _ _) (by norm_num)
    _ ≤ 3 * (16 * Real.sqrt (weightedSq t Y) * 2 * 2) := by gcongr
    _ = _ := by ring

private theorem second_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {H : Mat} (hX : ‖(1 : Mat) + H‖ ≤ 2) (Y : Mat) :
    |second t H Y| ≤ 192 * weightedSq t Y := by
  rw [second_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  calc
    _ ≤ 6 * (16 * ‖(1 : Mat) + H‖ * weightedSq t Y) :=
      mul_le_mul_of_nonneg_left (massForm_two_marks ht ht1 _ _) (by norm_num)
    _ ≤ 6 * (16 * 2 * weightedSq t Y) := by
      gcongr <;> exact weightedSq_nonneg ht Y
    _ = _ := by ring

private theorem mixed_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {H : Mat} (hX : ‖(1 : Mat) + H‖ ≤ 2) (K Y : Mat) :
    |mixed t H K Y| ≤ 192 * ‖K‖ * Real.sqrt (weightedSq t Y) := by
  let X : Mat := 1 + H
  let s := Real.sqrt (weightedSq t Y)
  rw [mixed_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  calc
    _ ≤ 3 * (|massForm t Y K X| + |massForm t Y X K|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ 3 * (16 * s * ‖K‖ * ‖X‖ + 16 * s * ‖X‖ * ‖K‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (massForm_one_mark ht ht1 _ _ _) (massForm_one_mark ht ht1 _ _ _))
        (by norm_num)
    _ ≤ 3 * (16 * s * ‖K‖ * 2 + 16 * s * 2 * ‖K‖) := by gcongr
    _ = _ := by ring

private theorem third_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (K Y : Mat) :
    |third t K Y| ≤ 96 * ‖K‖ * weightedSq t Y := by
  rw [third_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  exact (mul_le_mul_of_nonneg_left (massForm_two_marks ht ht1 K Y) (by norm_num)).trans_eq
    (by ring)

private def g₁ (x : ℝ) : ℝ := Real.log (x / 2) + 1
private def g₂ (x : ℝ) : ℝ := x⁻¹
private def g₃ (x : ℝ) : ℝ := -(x ^ 2)⁻¹

private theorem logHalf_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun v : ℝ => Real.log (v / 2)) x⁻¹ x := by
  have h := ((hasDerivAt_id x).div_const 2).log (by
    simpa only [id_eq] using div_ne_zero hx (by norm_num : (2 : ℝ) ≠ 0))
  refine h.congr_deriv ?_
  change (1 : ℝ) / 2 / (x / 2) = x⁻¹
  field_simp [hx] <;> ring

private theorem g_hasDerivAt {x : ℝ} (hx : x ≠ 0) : HasDerivAt g (g₁ x) x := by
  refine ((hasDerivAt_id x).mul (logHalf_hasDerivAt hx)).congr_deriv ?_
  simp [g₁, hx]

private theorem g₁_hasDerivAt {x : ℝ} (hx : x ≠ 0) : HasDerivAt g₁ (g₂ x) x :=
  (logHalf_hasDerivAt hx).add_const 1

private theorem g₂_hasDerivAt {x : ℝ} (hx : x ≠ 0) : HasDerivAt g₂ (g₃ x) x :=
  hasDerivAt_inv hx

private theorem g_bounds {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 4) :
    |g₁ x| ≤ 2 ∧ |g₂ x| ≤ 1 ∧ |g₃ x| ≤ 1 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx.1
  have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
    (show (1 : ℝ) / 2 ≤ x / 2 by linarith [hx.1])
  have hhi := Real.log_le_log (div_pos hx0 (by norm_num : (0 : ℝ) < 2))
    (show x / 2 ≤ 2 by linarith [hx.2])
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hhalf : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hhalf] at hlo
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold g₁
    linarith
  · unfold g₁
    linarith
  · rw [g₂, abs_of_nonneg (inv_nonneg.mpr hx0.le)]
    exact (inv_le_one₀ hx0).2 hx.1
  · rw [g₃, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (x ^ 2)⁻¹)]
    exact (inv_le_one₀ (pow_pos hx0 _)).2 (one_le_pow₀ hx.1)

private def hessianFormula (t : ℝ) (H Y : Mat) : ℝ :=
  g₂ (mass t H) * (first t H Y) ^ 2 + g₁ (mass t H) * second t H Y

private theorem mass_near {t : ℝ} {H K : Mat} (hm : mass t H ≠ 0) :
    ∀ᶠ u : ℝ in 𝓝 0, mass t (H + u • K) ≠ 0 :=
  (mass_line t H K 0).continuousAt.eventually_ne (by simpa using hm)

private theorem hasDerivAt_massLog_deriv {t : ℝ} {H Y : Mat} (hm : mass t H ≠ 0) :
    HasDerivAt (deriv fun y : ℝ => massLog t (H + y • Y)) (hessianFormula t H Y) 0 := by
  have hm' := mass_line t H Y 0
  have hf' := first_line t H Y 0
  simp only [zero_smul, add_zero] at hm' hf'
  have hg₁ := (g₁_hasDerivAt hm).comp_of_eq 0 hm' (by simp)
  have hd : HasDerivAt
      (fun y : ℝ => g₁ (mass t (H + y • Y)) * first t (H + y • Y) Y)
      (hessianFormula t H Y) 0 := by
    refine (hg₁.mul hf').congr_deriv ?_
    simp only [Function.comp_def, zero_smul, add_zero, hessianFormula]
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [mass_near (K := Y) hm] with y hy
  simpa only [massLog, Function.comp_def] using
    (((g_hasDerivAt hy).comp y (mass_line t H Y y)).deriv)

private theorem hessian_eq {t : ℝ} {H Y : Mat} (hm : mass t H ≠ 0) :
    massLogHessian t H Y = hessianFormula t H Y :=
  (hasDerivAt_massLog_deriv hm).deriv

private def mixedChain (t : ℝ) (H K Y : Mat) : ℝ :=
  g₃ (mass t H) * first t H K * (first t H Y) ^ 2 +
    g₂ (mass t H) * (second t H Y * first t H K + 2 * first t H Y * mixed t H K Y) +
    g₁ (mass t H) * third t K Y

private theorem mixed_chain_hasDerivAt {t : ℝ} {H K Y : Mat} (hm : mass t H ≠ 0) :
    HasDerivAt (fun k : ℝ => massLogHessian t (H + k • K) Y) (mixedChain t H K Y) 0 := by
  have hm' := mass_line t H K 0
  have hf' := mixed_line t H K Y 0
  have hs' := second_line t H K Y 0
  simp only [zero_smul, add_zero] at hm' hf'
  have hg₁ := (g₁_hasDerivAt hm).comp_of_eq 0 hm' (by simp)
  have hg₂ := (g₂_hasDerivAt hm).comp_of_eq 0 hm' (by simp)
  have hd : HasDerivAt (fun k : ℝ => hessianFormula t (H + k • K) Y)
      (mixedChain t H K Y) 0 := by
    refine ((hg₂.mul (hf'.pow 2)).add (hg₁.mul hs')).congr_deriv ?_
    simp only [Function.comp_def, Pi.pow_apply, zero_smul, add_zero, mixedChain]
    ring
  exact hd.congr_of_eventuallyEq ((mass_near (K := K) hm).mono fun _ hk => hessian_eq hk)

private theorem abs_mixedChain_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {H : Mat} (hX : ‖(1 : Mat) + H‖ ≤ 2) (hm : mass t H ∈ Icc (1 : ℝ) 4)
    (K Y : Mat) :
    |mixedChain t H K Y| ≤ 7188672 * ‖K‖ * weightedSq t Y := by
  let W := weightedSq t Y
  let s := Real.sqrt W
  have hW : 0 ≤ W := weightedSq_nonneg ht Y
  have hsq : s ^ 2 = W := Real.sq_sqrt hW
  have hK := first_unweighted_le (t := t) ht1 hX K
  have hY := first_weighted_le ht ht1 hX Y
  have hYY := second_le ht ht1 hX Y
  have hKY := mixed_le ht ht1 hX K Y
  have hKYY := third_le ht ht1 K Y
  obtain ⟨hg₁, hg₂, hg₃⟩ := g_bounds hm
  calc
    _ ≤ |g₃ (mass t H)| * |first t H K| * |first t H Y| ^ 2 +
          |g₂ (mass t H)| *
            (|second t H Y| * |first t H K| + 2 * |first t H Y| * |mixed t H K Y|) +
          |g₁ (mass t H)| * |third t K Y| := by
        unfold mixedChain
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · simp only [abs_mul, abs_pow, le_refl]
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), le_refl]
        · simp only [abs_mul, le_refl]
    _ ≤ 1 * (192 * ‖K‖) * (192 * s) ^ 2 +
          1 * ((192 * W) * (192 * ‖K‖) + 2 * (192 * s) * (192 * ‖K‖ * s)) +
          2 * (96 * ‖K‖ * W) := by
        gcongr <;>
          first | exact hK | exact hY | exact hYY | exact hKY | exact hKYY
                | exact hg₁ | exact hg₂ | exact hg₃ | positivity
    _ = ((192 : ℝ) ^ 3 + 2 * 192 ^ 2) * ‖K‖ * s ^ 2 +
          ((192 : ℝ) ^ 2 + 2 * 96) * ‖K‖ * W := by ring
    _ = _ := by rw [hsq]; ring

/-- At any center in the physical ball the mass-log Hessian has the bounded
mixed derivative in the arbitrary real Hermitian direction K. -/
theorem hasDerivAt_massLogHessian {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    {H K Y : Mat} (hH : H.IsHermitian) (_hK : K.IsHermitian) (_hY : Y.IsHermitian)
    (hn : ‖H‖ ≤ 1 / 16) :
    ∃ d : ℝ, HasDerivAt (fun k : ℝ => massLogHessian t (H + k • K) Y) d 0 ∧
      alpha (1 / t) * |d| ≤ 1797168 * ‖K‖ * weightedSq t Y := by
  have hm := mass_mem_Icc ht.le ht32 hH hn
  have hm0 : 0 < mass t H := zero_lt_one.trans_le hm.1
  have hX : ‖(1 : Mat) + H‖ ≤ 2 := (norm_add_le _ _).trans (by
    rw [norm_one]
    linarith)
  have ha := alpha_nonneg_le_quarter ht ht32
  refine ⟨mixedChain t H K Y, mixed_chain_hasDerivAt hm0.ne', ?_⟩
  calc
    _ ≤ alpha (1 / t) * (7188672 * ‖K‖ * weightedSq t Y) :=
      mul_le_mul_of_nonneg_left (abs_mixedChain_le ht.le (by linarith) hX hm K Y) ha.1
    _ ≤ (1 / 4 : ℝ) * (7188672 * ‖K‖ * weightedSq t Y) :=
      mul_le_mul_of_nonneg_right ha.2
        (mul_nonneg (by positivity) (weightedSq_nonneg ht.le Y))
    _ = _ := by ring

/-- Uniform variation of the coefficient-scaled Hessian from zero to H. -/
theorem hessian_variation {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    {H Y : Mat} (hH : H.IsHermitian) (hY : Y.IsHermitian) (hn : ‖H‖ ≤ 1 / 16) :
    alpha (1 / t) * |massLogHessian t H Y - massLogHessian t 0 Y| ≤
      1797168 * ‖H‖ * weightedSq t Y := by
  let a := alpha (1 / t)
  let f (u : ℝ) := a * massLogHessian t (u • H) Y
  have ha := (alpha_nonneg_le_quarter ht ht32).1
  have hf (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ∃ d : ℝ, HasDerivAt f d u ∧ ‖d‖ ≤ 1797168 * ‖H‖ * weightedSq t Y := by
    have hnorm : ‖u • H‖ ≤ 1 / 16 := by
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg H) hu.2).trans hn
    obtain ⟨d, hd, hb⟩ := hasDerivAt_massLogHessian ht ht32
      (hH.smul (IsSelfAdjoint.all u)) hH hY hnorm
    have hzero :
        HasDerivAt (fun k : ℝ => massLogHessian t (u • H + k • H) Y) d (u + -u) := by
      simpa only [add_neg_cancel] using hd
    have hshift : HasDerivAt (fun v : ℝ => massLogHessian t (v • H) Y) d u := by
      refine (hzero.comp_add_const u (-u)).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
      change massLogHessian t (v • H) Y = massLogHessian t (u • H + (v + -u) • H) Y
      rw [← add_smul, show u + (v + -u) = v by ring]
    refine ⟨a * d, hshift.const_mul a, ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
    exact hb
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun u hu => (hf u hu).choose_spec.1.differentiableAt)
    (fun u hu => by
      rw [(hf u hu).choose_spec.1.deriv]
      exact (hf u hu).choose_spec.2)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  change ‖a * massLogHessian t ((1 : ℝ) • H) Y - a * massLogHessian t ((0 : ℝ) • H) Y‖ ≤ _ at h
  rw [one_smul, zero_smul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha] at h
  simpa using h

/-- The same variation estimate at every point of the segment. -/
theorem hessian_variation_along {t u : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    (hu : u ∈ Icc (0 : ℝ) 1) {H Y : Mat} (hH : H.IsHermitian) (hY : Y.IsHermitian)
    (hn : ‖H‖ ≤ 1 / 16) :
    alpha (1 / t) * |massLogHessian t (u • H) Y - massLogHessian t 0 Y| ≤
      1797168 * u * ‖H‖ * weightedSq t Y := by
  have hnorm : ‖u • H‖ ≤ 1 / 16 := by
    rw [norm_smul, Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg H) hu.2).trans hn
  have h := hessian_variation ht ht32 (hH.smul (IsSelfAdjoint.all u)) hY hnorm
  simpa only [norm_smul, Real.norm_of_nonneg hu.1, mul_assoc] using h

end WuColdMassHessian
