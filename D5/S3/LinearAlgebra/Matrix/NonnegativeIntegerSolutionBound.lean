/- GID: D5/S3/LinearAlgebra/Matrix/NonnegativeIntegerSolutionBound
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A bounded integer matrix with a nonnegative integer solution has a quantitatively bounded solution. -/
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! A finite bound for nonnegative integer solutions of integer systems. -/

namespace D5.S3.LinearAlgebra.Matrix.NonnegativeIntegerSolutionBound

open Matrix Finset Set
open scoped Matrix Nat BigOperators

theorem small_nonnegative_integer_solution {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) (C : ℕ)
    (entry : ∀ i j, |A i j| ≤ (C : ℤ)) (rhs : ∀ i, |b i| ≤ (C : ℤ))
    (feasible : ∃ x : n → ℕ, ∀ i, ∑ j, A i j * (x j : ℤ) = b i) :
    ∃ x : n → ℕ, (∀ i, ∑ j, A i j * (x j : ℤ) = b i) ∧
      ∀ j, x j ≤ (2 * ((Fintype.card n + 1) * C) + 1) ^ Fintype.card m := by
  classical
  let solves (x : n → ℕ) := ∀ i, ∑ j, A i j * (x j : ℤ) = b i
  let P (T : ℕ) := ∃ x : n → ℕ, solves x ∧ (∑ j, x j) = T
  have existsP : ∃ T, P T := by
    obtain ⟨x, hx⟩ := feasible
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, minimum⟩ := Nat.find_spec existsP
  have least (y : n → ℕ) (hy : solves y) : (∑ j, x j) ≤ ∑ j, y j := by
    rw [minimum]
    exact Nat.find_min' existsP ⟨y, hy, rfl⟩
  refine ⟨x, hx, fun j => ?_⟩
  let d := x j
  by_cases positive : 0 < d
  · let w (t : Fin d) (u : n) := t.val * x u / d
    let read (t : Fin d) (i : m) : ℤ := ∑ u, A i u * (w t u : ℤ)
    have monotone_w {s t : Fin d} (hst : s.val ≤ t.val) (u : n) : w s u ≤ w t u :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ hst)
    have w_le (t : Fin d) (u : n) : w t u ≤ x u :=
      calc
        w t u ≤ d * x u / d := Nat.div_le_div_right (Nat.mul_le_mul_right _ t.isLt.le)
        _ = x u := Nat.mul_div_cancel_left _ positive
    have at_j (t : Fin d) : w t j = t.val := Nat.mul_div_cancel _ positive
    have separate {s t : Fin d} (hlt : s.val < t.val) (equal : read s = read t) : False := by
      let remove (u : n) := w t u - w s u
      let y (u : n) := x u - remove u
      have remove_le (u : n) : remove u ≤ x u :=
        (Nat.sub_le _ _).trans (w_le t u)
      have cast_remove (u : n) : (remove u : ℤ) = (w t u : ℤ) - (w s u : ℤ) :=
        Int.ofNat_sub (monotone_w hlt.le u)
      have cast_y (u : n) : (y u : ℤ) = (x u : ℤ) - (remove u : ℤ) :=
        Int.ofNat_sub (remove_le u)
      have ysol : solves y := by
        intro i
        have same : read s i = read t i := congrFun equal i
        simp only [cast_y, cast_remove, mul_sub, sum_sub_distrib]
        change (∑ u, A i u * (x u : ℤ)) - (read t i - read s i) = b i
        rw [hx i, same, sub_self, sub_zero]
      have smaller : (∑ u, y u) < ∑ u, x u := by
        apply sum_lt_sum (fun u _ => Nat.sub_le _ _)
        refine ⟨j, mem_univ j, ?_⟩
        have upper := remove_le j
        have lower : 0 < remove j := by dsimp only [remove]; rw [at_j, at_j]; omega
        change x j - remove j < x j
        omega
      exact smaller.not_ge (least y ysol)
    have injRead : Function.Injective read := by
      intro s t eq
      rcases lt_trichotomy s.val t.val with h | h | h
      · exact (separate h eq).elim
      · exact Fin.ext h
      · exact (separate h eq.symm).elim
    let L := (Fintype.card n + 1) * C
    have box (t : Fin d) (i : m) : |read t i| ≤ (L : ℤ) := by
      let rem (u : n) := t.val * x u % d
      have split (u : n) :
          (d : ℤ) * (w t u : ℤ) + (rem u : ℤ) = (t.val : ℤ) * (x u : ℤ) := by
        exact_mod_cast (Nat.add_comm _ _).trans (Nat.mod_add_div (t.val * x u) d)
      have rem_le (u : n) : (rem u : ℤ) ≤ (d : ℤ) :=
        Nat.cast_le.mpr (Nat.mod_lt _ positive).le
      have t_le : (t.val : ℤ) ≤ (d : ℤ) := Nat.cast_le.mpr t.isLt.le
      have scaled : (d : ℤ) * read t i =
          (t.val : ℤ) * b i - ∑ u, A i u * (rem u : ℤ) := by
        rw [← hx i]
        simp only [read, Finset.mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro u _
        linarith only [congrArg (fun z : ℤ => A i u * z) (split u)]
      have bound :
          |(d : ℤ) * read t i| ≤ (d : ℤ) * (L : ℤ) := by
        rw [scaled]
        calc
          _ ≤ |(t.val : ℤ) * b i| + |∑ u, A i u * (rem u : ℤ)| := abs_sub _ _
          _ ≤ (d : ℤ) * (C : ℤ) + ∑ _ : n, (d : ℤ) * (C : ℤ) := by
            apply add_le_add
            · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (t.val : ℤ))]
              exact mul_le_mul t_le (rhs i) (abs_nonneg _) (by positivity)
            · apply (abs_sum_le_sum_abs _ _).trans
              apply sum_le_sum
              intro u _
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (rem u : ℤ)), mul_comm]
              exact mul_le_mul (rem_le u) (entry i u) (abs_nonneg _) (by positivity)
          _ = _ := by simp [L]; ring
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ))] at bound
      exact le_of_mul_le_mul_left bound (by exact_mod_cast positive)
    let encode (t : Fin d) (i : m) : Fin (2 * L + 1) :=
      ⟨(read t i + (L : ℤ)).toNat, by
        obtain ⟨lo, hi⟩ := abs_le.mp (box t i)
        omega⟩
    have injective : Function.Injective encode := by
      intro s t eq
      apply injRead
      funext i
      have same := congrArg Fin.val (congrFun eq i)
      change (read s i + (L : ℤ)).toNat = (read t i + (L : ℤ)).toNat at same
      have hs := (abs_le.mp (box s i)).1
      have ht := (abs_le.mp (box t i)).1
      omega
    simpa [L, d] using Fintype.card_le_of_injective encode injective
  · have zero : x j = 0 := Nat.eq_zero_of_not_pos positive
    simp [zero]

end D5.S3.LinearAlgebra.Matrix.NonnegativeIntegerSolutionBound
