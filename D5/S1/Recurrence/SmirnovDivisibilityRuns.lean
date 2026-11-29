/- GID: D5/S1/Recurrence/SmirnovDivisibilityRuns
   generality: I
   mirror-B: D5/B/S1/Recurrence/SmirnovDivisibilityRuns
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: Smirnov's seed-box maximum for divisibility runs tends to infinity. -/

/- admission_basis: open-problem-resolution
   preregistration: https://github.com/the-omega-institute/trureturing/issues/35894
   proof_shape: content (result)
   escape_witness: Scaling the odd Tribonacci sequence by the Fibonacci prefix product
   yields a finite run of length at least r in every seed box of radius at least the product.
   Direct frozen dependencies: D5/S1/Recurrence/LangFibDyadicIndexDivisibility.result,
   statement_id sha256:443552ae626371eb0174e37c9ae9b651e91151d517e83b4fa2caa4f3ab3d4e36
   on the live path through witness_failure. -/

import OmegaBuild.Commands
import D5.S1.Recurrence.LangFibDyadicIndexDivisibility
import Mathlib.Algebra.LinearRecurrence
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic

compile_only_with_mathlib

namespace D5.S1.Recurrence.SmirnovDivisibilityRuns

open scoped BigOperators

set_option autoImplicit false

private def onesRecurrence (R : Type) (order : ℕ) [CommSemiring R] :
    LinearRecurrence R :=
  ⟨order, fun _ => 1⟩

-- Lean index i is paper index n = i + 1.
private def denominator (s : Fin 5 → ℤ) : ℕ → ℤ :=
  (onesRecurrence ℤ 2).mkSol ![s 0, s 1]

private def numerator (s : Fin 5 → ℤ) : ℕ → ℤ :=
  (onesRecurrence ℤ 3).mkSol ![s 2, s 3, s 4]

private def RunUpTo (s : Fin 5 → ℤ) (r : ℕ) : Prop :=
  ∀ i < r, denominator s i ≠ 0 ∧ denominator s i ∣ numerator s i

private noncomputable def runLength (s : Fin 5 → ℤ) : ℕ∞ :=
  ⨆ r : {r : ℕ // RunUpTo s r}, (r.val : ℕ∞)

private def seedBox (B : ℕ) : Finset (Fin 5 → ℤ) :=
  (Fintype.piFinset (fun _ : Fin 5 => Finset.Icc (-(B : ℤ)) B)).filter fun s =>
    (s 0 ≠ 0 ∨ s 1 ≠ 0) ∧ (s 2 ≠ 0 ∨ s 3 ≠ 0 ∨ s 4 ≠ 0)

/-- The maximum run length in Smirnov's admissible seed box, with the
empty-box convention zero at B = 0. -/
noncomputable def E (B : ℕ) : ℕ∞ :=
  (seedBox B).sup runLength

private def witness (M : ℕ) : Fin 5 → ℤ :=
  ![1, 1, M, M, M]

private def oddTribonacci : ℕ → ℕ :=
  (onesRecurrence ℕ 3).mkSol (fun _ => 1)

private theorem oddTribonacci_step (n : ℕ) :
    oddTribonacci (n + 3) = oddTribonacci n + oddTribonacci (n + 1) +
      oddTribonacci (n + 2) := by
  have h := (onesRecurrence ℕ 3).is_sol_mkSol (fun _ => 1) n
  change oddTribonacci (n + 3) = ∑ j : Fin 3, 1 * oddTribonacci (n + j.val) at h
  simpa only [Fin.sum_univ_three, one_mul, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
    using h

private theorem denominator_witness (M i : ℕ) :
    denominator (witness M) i = (Nat.fib (i + 1) : ℤ) := by
  symm
  refine (onesRecurrence ℤ 2).eq_mk_of_is_sol_of_eq_init
    (u := fun n => (Nat.fib (n + 1) : ℤ)) (init := ![1, 1]) ?_ ?_ i
  · intro n
    change (Nat.fib (n + 2 + 1) : ℤ) = ∑ j : Fin 2, 1 * (Nat.fib (n + j.val + 1) : ℤ)
    rw [Fin.sum_univ_two]
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, Nat.fib_add_two, Nat.cast_add]
    simp only [one_mul, Fin.val_zero, Fin.val_one, add_zero]
  · intro j
    change Fin 2 at j
    fin_cases j <;> rfl

private theorem numerator_witness (M i : ℕ) :
    numerator (witness M) i = (M : ℤ) * (oddTribonacci i : ℤ) := by
  symm
  refine (onesRecurrence ℤ 3).eq_mk_of_is_sol_of_eq_init
    (u := fun n => (M : ℤ) * (oddTribonacci n : ℤ)) (init := ![M, M, M]) ?_ ?_ i
  · intro n
    change (M : ℤ) * (oddTribonacci (n + 3) : ℤ) =
      ∑ j : Fin 3, 1 * ((M : ℤ) * (oddTribonacci (n + j.val) : ℤ))
    simp only [Fin.sum_univ_three, one_mul, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
      oddTribonacci_step n, Nat.cast_add, mul_add]
  · intro j
    change Fin 3 at j
    have h := (onesRecurrence ℕ 3).mkSol_eq_init (fun _ => 1) j
    change oddTribonacci j.val = 1 at h
    rw [h, Nat.cast_one, mul_one]
    fin_cases j <;> rfl

private theorem odd_oddTribonacci (i : ℕ) : Odd (oddTribonacci i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < 3
    · have h := (onesRecurrence ℕ 3).mkSol_eq_init (fun _ => 1) ⟨i, hi⟩
      change oddTribonacci i = 1 at h
      simpa [h]
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 3 := ⟨i - 3, by omega⟩
      rw [oddTribonacci_step]
      exact ((ih n (by omega)).add_odd (ih (n + 1) (by omega))).add_odd
        (ih (n + 2) (by omega))

private theorem witness_failure (M : ℕ) (hM : 0 < M) :
    ∃ i, ¬ denominator (witness M) i ∣ numerator (witness M) i := by
  let n := 3 * 2 ^ (M + 1)
  have hn : 0 < n := by positivity
  refine ⟨n - 1, ?_⟩
  rw [denominator_witness, numerator_witness, ← Nat.cast_mul,
    show n - 1 + 1 = n by omega, Int.natCast_dvd_natCast]
  intro hdvd
  have hpow : 2 ^ (M + 3) ∣ Nat.fib n := by
    simpa [n, show M + 3 - 2 = M + 1 by omega, mul_comm] using
      LangFibDyadicIndexDivisibility.result (M + 3) 1 (by omega)
  have hcoprime : Nat.Coprime (2 ^ (M + 3)) (oddTribonacci (n - 1)) :=
    (Nat.coprime_two_left.mpr (odd_oddTribonacci (n - 1))).pow_left _
  have hlarge : M < 2 ^ (M + 3) :=
    (by omega : M < M + 3).trans Nat.lt_two_pow_self
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd hM
    (hcoprime.dvd_mul_right.mp (hpow.trans hdvd)))

private theorem witness_runLength (r M : ℕ) (hM : 0 < M)
    (hprod : M = ∏ i ∈ Finset.range r, Nat.fib (i + 1)) :
    r ≤ (runLength (witness M)).toNat := by
  have hprefix : RunUpTo (witness M) r := by
    intro i hi
    rw [denominator_witness, numerator_witness]
    have hpositive : 0 < Nat.fib (i + 1) := Nat.fib_pos.2 (by omega)
    have hdvd : Nat.fib (i + 1) ∣ M := by
      rw [hprod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
    exact ⟨by exact_mod_cast hpositive.ne',
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdvd) _⟩
  have hlower : (r : ℕ∞) ≤ runLength (witness M) :=
    le_iSup (fun l : {l : ℕ // RunUpTo (witness M) l} => (l.val : ℕ∞)) ⟨r, hprefix⟩
  obtain ⟨i, hfail⟩ := witness_failure M hM
  have hupper : runLength (witness M) ≤ (i : ℕ∞) := by
    apply iSup_le
    intro l
    exact_mod_cast Nat.le_of_not_gt (fun h => hfail (l.property i h).2)
  simpa using ENat.toNat_le_toNat hlower (ne_top_of_le_ne_top (by simp) hupper)

/-- Smirnov's eventual lower bound for every target length. -/
theorem result : ∀ r : ℕ, ∃ B₀ : ℕ, 1 ≤ B₀ ∧
    ∀ B : ℕ, B₀ ≤ B → (r : ℕ∞) ≤ E B := by
  intro r
  let M := ∏ i ∈ Finset.range r, Nat.fib (i + 1)
  have hM : 0 < M :=
    Finset.prod_pos (fun i _ => Nat.fib_pos.2 (by omega))
  refine ⟨M, hM, ?_⟩
  intro B hB
  have hmem : witness M ∈ seedBox B := by
    rw [seedBox, Finset.mem_filter, Fintype.mem_piFinset]
    have hBint : (M : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
    have hMint : (0 : ℤ) < M := by exact_mod_cast hM
    constructor
    · intro j
      rw [Finset.mem_Icc]
      fin_cases j
      all_goals
        first
        | change -(B : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ B
        | change -(B : ℤ) ≤ M ∧ (M : ℤ) ≤ B
        omega
    · exact ⟨Or.inl (by simp [witness]), Or.inl (by simpa [witness] using hMint.ne')⟩
  have hrun := witness_runLength r M hM rfl
  have hcast : (r : ℕ∞) ≤ ((runLength (witness M)).toNat : ℕ∞) := by exact_mod_cast hrun
  exact (hcast.trans (ENat.natCast_toNat_le_self _)).trans (Finset.le_sup hmem)

end D5.S1.Recurrence.SmirnovDivisibilityRuns
