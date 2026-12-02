/- GID: D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation
   generality: I
   mirror-B: D5/B/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.claim; result=D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.result; claim=D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.claim
   digest: Two positive chiral samples fail to certify global Nevanlinna positivity. -/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# A chiral resolvent with insufficient affine correction

The source port is the first coordinate of the self-adjoint chiral double
of the scalar operator one. Its Weyl function is an entry of the ordinary
matrix inverse. A positive affine correction does not make two prescribed
Nevanlinna samples a certificate for all upper-half-plane samples.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace D5.S3.Weil.Pick.ChiralTwoSamplePositivityRefutation

/-- The self-adjoint chiral double of the scalar operator one. -/
def chiralDouble : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The first-coordinate port of the ordinary chiral resolvent. -/
def weyl (z : ℂ) : ℂ :=
  ((chiralDouble - z • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹) 0 0

/-- Quadratic normalization with a real affine correction. -/
def transfer (b : ℝ) (z : ℂ) : ℂ := (1 + z ^ 2) * weyl z + b * z

/-- The complete divided-difference Gram at the supplied samples. -/
def gram {n : ℕ} (b : ℝ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (transfer b (z i) - star (transfer b (z j))) / (z i - star (z j))

/-- The proposed implication quantifies over all positive corrections and all
finite sets of upper-half-plane samples. -/
def claim : Prop :=
  ∀ b : ℝ, 0 < b →
    (gram b ![Complex.I, 2 * Complex.I]).PosSemidef →
    ∀ (n : ℕ) (z : Fin n → ℂ), (∀ i, 0 < (z i).im) → (gram b z).PosSemidef

private theorem weyl_eq (z : ℂ) (hz : 0 < z.im) :
    weyl z = z / (1 - z ^ 2) := by
  have hd : 1 - z ^ 2 ≠ 0 := by
    intro h
    have hs : z ^ 2 = 1 := (sub_eq_zero.mp h).symm
    rcases sq_eq_one_iff.mp hs with h1 | h1
    · subst z; norm_num at hz
    · subst z; norm_num at hz
  have hinv : (chiralDouble - z • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
      (1 - z ^ 2)⁻¹ • (!![z, 1; 1, z] : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chiralDouble, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply] <;>
      field_simp [hd] <;> ring
  rw [weyl, hinv]
  simp [div_eq_mul_inv, mul_comm]

private def samples : Fin 3 → ℂ := ![Complex.I, 2 * Complex.I, 3 * Complex.I]

private theorem nominal_values (j : Fin 3) :
    transfer (9 / 10) (samples j) =
      (![9 / 10 * Complex.I, 3 / 5 * Complex.I, 3 / 10 * Complex.I] : Fin 3 → ℂ) j := by
  have hj : 0 < (samples j).im := by fin_cases j <;> norm_num [samples]
  rw [transfer, weyl_eq _ hj]
  fin_cases j <;> apply Complex.ext <;>
    norm_num [samples, Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two]

private theorem nominal_gram : gram (9 / 10) samples =
    (!![9 / 10, 1 / 2, 3 / 10;
        1 / 2, 3 / 10, 9 / 50;
        3 / 10, 9 / 50, 1 / 10] : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  simp only [gram, nominal_values]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [samples, Complex.star_def, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem two_gram : gram (9 / 10) ![Complex.I, 2 * Complex.I] =
    (!![9 / 10, 1 / 2; 1 / 2, 3 / 10] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have he (i : Fin 2) : (![Complex.I, 2 * Complex.I] : Fin 2 → ℂ) i =
      samples (Fin.castSucc i) := by fin_cases i <;> rfl
  ext i j
  change (transfer (9 / 10) _ - star (transfer (9 / 10) _)) / (_ - star _) = _
  rw [he i, he j]
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ =>
    M (Fin.castSucc i) (Fin.castSucc j)) nominal_gram
  fin_cases i <;> fin_cases j <;> exact h

private theorem two_positive :
    (gram (9 / 10) ![Complex.I, 2 * Complex.I]).PosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![9 / 10, 1 / 45]
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 5 / 9; 0, 1]
  have hA : A.PosSemidef := by
    change (Matrix.diagonal (![9 / 10, 1 / 45] : Fin 2 → ℂ)).PosSemidef
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  have hfactor : Lᴴ * A * L = gram (9 / 10) ![Complex.I, 2 * Complex.I] := by
    rw [two_gram]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, L, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.conjTranspose_apply, starRingEnd_apply, Complex.star_def]
  rw [← hfactor]
  exact hA.conjTranspose_mul_mul_same L

/-- Positivity at the first two prescribed locations does not certify global
Nevanlinna positivity for a self-adjoint chiral port. -/
theorem result : ¬ claim := by
  intro h
  have hp : (gram (9 / 10) samples).PosSemidef :=
    h (9 / 10) (by norm_num) two_positive 3 samples
      (by intro i; fin_cases i <;> norm_num [samples])
  have hn := hp.dotProduct_mulVec_nonneg (![1, -5, 5] : Fin 3 → ℂ)
  rw [nominal_gram] at hn
  have hr := (Complex.nonneg_iff.mp hn).1
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Complex.star_def] at hr

end D5.S3.Weil.Pick.ChiralTwoSamplePositivityRefutation
