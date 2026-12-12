import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Instances shared by the audits of the mirror conjugate disc module: the inclusion of `ℚ⟮lam⟯`
in `ℂ`, the disc conditions at `τ = 0`, `2` and `-2`, and a rational start outside the list. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Complex Metric Polynomial
open scoped Real

/-! ### Shared instances -/

/-- The inclusion of `ℚ⟮lam⟯` in `ℂ`. -/
def inclC (lam : ℝ) : ℚ⟮lam⟯ →+* ℂ := (algebraMap ℝ ℂ).comp (ℚ⟮lam⟯).val.toRingHom

theorem inclC_gen (lam : ℝ) : inclC lam (AdjoinSimple.gen ℚ lam) = (lam : ℂ) := by
  simp [inclC]

/-- With `τ = 0` every step after the first lands on `2`. -/
theorem iter_zero_mul (k : ℕ) (x : ℂ) : (fun s : ℂ => 0 * s + 2)^[k + 1] x = 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp

theorem oneDisc_zero : OneDisc 0 := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iter_zero_mul]
  simp

theorem twoDisc_zero : TwoDisc 0 (1 / 2) (1 / 2) := by
  intro k
  cases k with
  | zero => norm_num
  | succ k =>
    rw [iter_zero_mul, iter_zero_mul]
    norm_num

/-- `h^[k] 1 = 3 * 2 ^ k - 2` for `τ = 2`. -/
theorem iter_two (k : ℕ) :
    (fun s : ℂ => 2 * s + 2)^[k] 1 = ((3 * 2 ^ k - 2 : ℝ) : ℂ) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

theorem oneDisc_two : OneDisc 2 := by
  intro k hk
  rw [iter_two, Complex.ofReal_re, Complex.norm_ofNat]
  have : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith

/-- `OneDisc (-2)` fails at `k = 1`. -/
theorem not_oneDisc_neg_two : ¬ OneDisc (-2) := by
  intro h
  have := h 1 le_rfl
  norm_num at this

/-- `10` fails the right-hand side of the classification. -/
theorem rhs_ten : ¬ ((10 : ℚ) = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((10 : ℚ) - 1) = 10 + 2) := by
  rintro (h | ⟨k, hk⟩)
  · norm_num at h
  · have h1 : (3 * (-2 : ℤ) ^ k : ℚ) = 1 := by push_cast; linarith
    have h2 : (3 * (-2 : ℤ) ^ k) = 1 := by exact_mod_cast h1
    have := congrArg (· % 3) h2
    simp at this

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
