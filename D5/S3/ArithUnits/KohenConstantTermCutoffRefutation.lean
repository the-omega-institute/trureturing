/- GID: D5/S3/ArithUnits/KohenConstantTermCutoffRefutation
   generality: I
   mirror-B: D5/B/S3/ArithUnits/KohenConstantTermCutoffRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.claim; result=D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.result; claim=D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.claim
   digest: A degree-three integer Laurent polynomial refutes Kohen's constant-term cutoff. -/

/- Formalization classification
   proof_shape: result: content
   escape_witness: none
   admission_basis: open-problem-resolution (#43309, Refuted)
   Direct frozen dependencies: none
-/

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.IntervalCases

/-! # Kohen's constant-term cutoff conjecture

The public result is the designated refutation result (`basis=refutes`) and is exempt
from four-slot escape registration (CLAUDE.md §3.9).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ArithUnits.KohenConstantTermCutoffRefutation

open LaurentPolynomial (T)
open Polynomial (X)

/-- Maximum absolute exponent in the support, with degree zero for the zero polynomial. -/
noncomputable def degree (P : LaurentPolynomial ℤ) : ℕ :=
  P.coeff.support.sup Int.natAbs

/-- The integer constant term of the indicated power. -/
noncomputable def constantTerm (P : LaurentPolynomial ℤ) (n : ℕ) : ℤ :=
  (P ^ n).coeff 0

/-- Kohen's Conjecture 13, the one-variable instance of Proposition 12
with cutoff `p ^ degree P`. -/
def claim : Prop :=
  ∀ (P : LaurentPolynomial ℤ) (p : ℕ), Nat.Prime p →
    (∃ n : ℕ, (p : ℤ) ∣ constantTerm P n) →
    ∃ n₀ : ℕ, n₀ < p ^ degree P ∧ (p : ℤ) ∣ constantTerm P n₀

private noncomputable def witness : LaurentPolynomial ℤ :=
  T (-2) + 1 + T 3

private noncomputable def shifted : Polynomial ℤ :=
  1 + X ^ 2 + X ^ 5

private theorem witness_degree : degree witness = 3 := by
  have coeff (k : ℤ) : witness.coeff k =
      ((if (-2 : ℤ) = k then 1 else 0) + (if (0 : ℤ) = k then 1 else 0) +
        (if (3 : ℤ) = k then 1 else 0) : ℤ) := by
    rw [witness, ← LaurentPolynomial.T_zero]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply]
  unfold degree
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    rw [Finsupp.mem_support_iff, coeff] at hk
    by_cases hm : (-2 : ℤ) = k
    · subst k
      decide
    by_cases hz : (0 : ℤ) = k
    · subst k
      decide
    by_cases hp : (3 : ℤ) = k
    · subst k
      decide
    · simp [hm, hz, hp] at hk
  · have hm : (3 : ℤ) ∈ witness.coeff.support := by
      rw [Finsupp.mem_support_iff, coeff]
      decide
    exact Finset.le_sup (f := Int.natAbs) hm

private theorem witness_shift : witness = shifted.toLaurent * T (-2) := by
  unfold witness shifted
  simp only [map_add, map_one, Polynomial.toLaurent_X_pow, add_mul, one_mul,
    ← LaurentPolynomial.T_add]
  norm_num

private theorem constantTerm_witness (n : ℕ) :
    constantTerm witness n = (shifted ^ n).coeff (2 * n) := by
  rw [constantTerm, witness_shift, mul_pow, ← map_pow, LaurentPolynomial.T_pow]
  have hindex : ((2 * n : ℕ) : ℤ) + (n : ℤ) * (-2) = 0 := by
    push_cast
    omega
  conv_lhs =>
    rw [← hindex]
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_add, mul_one,
    LaurentPolynomial.coeff_toLaurent]
  exact (Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _).trans
    (Polynomial.toFinsupp_apply _ _)

private theorem coeff_succ (n j : ℕ) :
    (shifted ^ (n + 1)).coeff j = (shifted ^ n).coeff j +
      (if 2 ≤ j then (shifted ^ n).coeff (j - 2) else 0) +
      (if 5 ≤ j then (shifted ^ n).coeff (j - 5) else 0) := by
  rw [pow_succ, shifted]
  simp only [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']

/-- The first `bound` integer coefficients, built from the preceding row. -/
private def row (bound : ℕ) : ℕ → List ℤ
  | 0 => List.ofFn fun j : Fin bound => if j.val = 0 then 1 else 0
  | n + 1 =>
    let previous := row bound n
    List.ofFn fun j : Fin bound =>
      previous.getD j.val 0 +
        (if 2 ≤ j.val then previous.getD (j.val - 2) 0 else 0) +
        (if 5 ≤ j.val then previous.getD (j.val - 5) 0 else 0)

private theorem getD_ofFn {bound j : ℕ} (f : Fin bound → ℤ) (hj : j < bound) :
    (List.ofFn f).getD j 0 = f ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj),
    List.getElem_ofFn]
  rfl

private theorem row_eq_coeff (bound n j : ℕ) (hj : j < bound) :
    (row bound n).getD j 0 = (shifted ^ n).coeff j := by
  induction n generalizing j with
  | zero =>
    simp only [row, getD_ofFn _ hj, pow_zero, Polynomial.coeff_one]
  | succ n ih =>
    rw [row, getD_ofFn _ hj, coeff_succ, ih j hj,
      ih (j - 2) (by omega), ih (j - 5) (by omega)]

private theorem witness_late : constantTerm witness 15 = 665666 := by
  rw [constantTerm_witness, ← row_eq_coeff 31 15 (2 * 15) (by decide)]
  decide

private theorem witness_early (n : ℕ) (hn : n < 8) : ¬ (2 : ℤ) ∣ constantTerm witness n := by
  rw [constantTerm_witness, ← row_eq_coeff 16 n (2 * n) (by omega)]
  interval_cases n <;> (rw [Int.dvd_iff_emod_eq_zero]; decide)

/-- The prime two and the Laurent polynomial `X⁻² + 1 + X³` refute the cutoff. -/
theorem result : ¬ claim := by
  intro cutoff
  have late : ∃ n : ℕ, (2 : ℤ) ∣ constantTerm witness n :=
    ⟨15, by rw [witness_late]; exact ⟨332833, by decide⟩⟩
  obtain ⟨n, hn, hdvd⟩ := cutoff witness 2 Nat.prime_two late
  rw [witness_degree] at hn
  exact witness_early n hn hdvd

end D5.S3.ArithUnits.KohenConstantTermCutoffRefutation
