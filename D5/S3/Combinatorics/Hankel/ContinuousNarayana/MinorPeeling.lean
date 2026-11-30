/- GID: D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling
   mirror-E: none(waiver:symbolic-jacobi-minor-factorization)
   anchors: []
   utility: none
   digest: Oriented Jacobi minors peel into interval continuants and forced entries. -/

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Peeling Jacobi minors for the continuous Narayana interpolation

The entries are those of Zeng, arXiv:2610.19548v3, (2.7), with
the lower weight indexed by the larger endpoint of its edge. The minor
factorization used there follows by expanding the first row or column,
or splitting off the maximal common initial interval.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Hankel.ContinuousNarayana

open Polynomial

/-- The zero-based Jacobi matrix with lower edge weights `X * C (b i)`. -/
def jacobiEntry (b : ℕ → ℝ) : Matrix ℕ ℕ ℝ[X] :=
  Matrix.of fun i j =>
    if i = j then 1 + X
    else if j = i + 1 then 1
    else if i = j + 1 then X * C (b i)
    else 0

private theorem jacobiEntry_zero (b : ℕ → ℝ) {i j : ℕ}
    (h : i + 1 < j ∨ j + 1 < i) : jacobiEntry b i j = 0 := by
  simp [jacobiEntry, show i ≠ j by omega, show j ≠ i + 1 by omega,
    show i ≠ j + 1 by omega]

/-- A finite Jacobi minor with both index sets in increasing order. -/
def jacobiMinor (b : ℕ → ℝ) {k : ℕ} (rows cols : Fin k ↪o ℕ) : ℝ[X] :=
  ((jacobiEntry b).submatrix rows cols).det

/-- The increasing enumeration of an interval starting at `s`. -/
def intervalIndices (s n : ℕ) : Fin n ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun i : Fin n => s + i.val) (by
    intro i j hij
    exact Nat.add_lt_add_left hij s)

/-- The interval continuant, expanded from its left endpoint. -/
def jacobiContinuant (b : ℕ → ℝ) (s : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 =>
      (1 + X) * jacobiContinuant b (s + 1) (n + 1) -
        X * C (b (s + 1)) * jacobiContinuant b (s + 2) n
termination_by n => n

private theorem det_first_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X])
    (h : ∀ j : Fin n, A 0 j.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h]

private theorem det_first_col {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X])
    (h : ∀ i : Fin n, A i.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h]

/-- The interval continuant is the determinant on the corresponding consecutive vertices. -/
theorem jacobiMinor_interval (b : ℕ → ℝ) (s n : ℕ) :
    jacobiMinor b (intervalIndices s n) (intervalIndices s n) = jacobiContinuant b s n := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    match n with
    | 0 => simp [jacobiMinor, jacobiContinuant]
    | 1 => simp [jacobiMinor, intervalIndices, jacobiContinuant, jacobiEntry]
    | n + 2 =>
      let A := (jacobiEntry b).submatrix (intervalIndices s (n + 2)) (intervalIndices s (n + 2))
      let B := A.submatrix Fin.succ (1 : Fin (n + 2)).succAbove
      have hA (j : Fin n) : A 0 j.succ.succ = 0 := by
        change jacobiEntry b (s + 0) (s + (j.val + 1 + 1)) = 0
        exact jacobiEntry_zero b (Or.inl (by omega))
      have hB (i : Fin n) : B i.succ 0 = 0 := by
        change jacobiEntry b (s + (i.val + 1 + 1))
          (s + ((1 : Fin (n + 2)).succAbove 0).val) = 0
        rw [Fin.one_succAbove_zero]
        exact jacobiEntry_zero b (Or.inr (by simp))
      have hA00 : A 0 0 = 1 + X := by
        change jacobiEntry b (s + 0) (s + 0) = 1 + X
        simp [jacobiEntry]
      have hA01 : A 0 (Fin.succ 0) = 1 := by
        change jacobiEntry b (s + 0) (s + (0 + 1)) = 1
        simp [jacobiEntry]
      have hB00 : B 0 0 = X * C (b (s + 1)) := by
        change jacobiEntry b (s + (0 + 1)) (s + ((1 : Fin (n + 2)).succAbove 0).val) = _
        simp [jacobiEntry, show s ≠ s + 1 + 1 by omega]
      have hA_tail : A.submatrix Fin.succ Fin.succ =
          (jacobiEntry b).submatrix (intervalIndices (s + 1) (n + 1))
            (intervalIndices (s + 1) (n + 1)) := by
        apply Matrix.ext
        intro i j
        change jacobiEntry b (s + (i.val + 1)) (s + (j.val + 1)) =
          jacobiEntry b (s + 1 + i.val) (s + 1 + j.val)
        congr 1 <;> omega
      have hB_tail : B.submatrix Fin.succ Fin.succ =
          (jacobiEntry b).submatrix (intervalIndices (s + 2) n)
            (intervalIndices (s + 2) n) := by
        apply Matrix.ext
        intro i j
        change jacobiEntry b (s + (i.val + 1 + 1))
          (s + ((1 : Fin (n + 2)).succAbove j.succ).val) =
            jacobiEntry b (s + 2 + i.val) (s + 2 + j.val)
        rw [Fin.one_succAbove_succ]
        simp only [Fin.val_succ]
        congr 1 <;> omega
      have hB_equiv : A.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove = B := by
        rw [Fin.succ_zero_eq_one]
      change A.det = jacobiContinuant b s (n + 2)
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hA00, hA01, hA,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_succ, Nat.zero_add,
        pow_one, neg_mul, hB_equiv]
      rw [det_first_col B hB, hB00, hA_tail, hB_tail]
      change (1 + X) * jacobiMinor b _ _ + -(X * C (b (s + 1)) * jacobiMinor b _ _) = _
      rw [ih (n + 1) (by omega) (s + 1), ih n (by omega) (s + 2), jacobiContinuant, sub_eq_add_neg]

/-- When the smallest row precedes the smallest column, the only possible
entry in the first row is the upper edge at the first column. -/
theorem jacobiMinor_peel_upper (b : ℕ → ℝ) {k : ℕ} (rows cols : Fin (k + 1) ↪o ℕ)
    (h : rows 0 < cols 0) :
    jacobiMinor b rows cols =
      if cols 0 = rows 0 + 1 then
        jacobiMinor b ((Fin.succOrderEmb k).trans rows) ((Fin.succOrderEmb k).trans cols)
      else 0 := by
  unfold jacobiMinor
  rw [det_first_row]
  · simp [jacobiEntry, (Nat.ne_of_lt h), show rows 0 ≠ cols 0 + 1 by omega]
  · intro j
    have hj : cols 0 < cols j.succ := cols.strictMono (Fin.succ_pos j)
    exact jacobiEntry_zero b (Or.inl (by omega))

/-- When the smallest column precedes the smallest row, the first column
forces the lower edge or makes the minor vanish. -/
theorem jacobiMinor_peel_lower (b : ℕ → ℝ) {k : ℕ} (rows cols : Fin (k + 1) ↪o ℕ)
    (h : cols 0 < rows 0) :
    jacobiMinor b rows cols =
      if rows 0 = cols 0 + 1 then X * C (b (rows 0)) *
        jacobiMinor b ((Fin.succOrderEmb k).trans rows) ((Fin.succOrderEmb k).trans cols)
      else 0 := by
  unfold jacobiMinor
  rw [det_first_col]
  · simp [jacobiEntry, (Nat.ne_of_gt h), show cols 0 ≠ rows 0 + 1 by omega]
  · intro i
    have hi : rows 0 < rows i.succ := rows.strictMono (Fin.succ_pos i)
    exact jacobiEntry_zero b (Or.inr (by omega))

private def suffixIndices {k q m : ℕ} (le : q + m ≤ k) (indices : Fin k ↪o ℕ) :
    Fin m ↪o ℕ :=
  ((Fin.natAddOrderEmb q).trans (Fin.castLEOrderEmb le)).trans indices

/-- Split off a common initial interval when one of the two suffixes
skips the next vertex. The condition also covers an empty suffix. -/
theorem jacobiMinor_peel_interval (b : ℕ → ℝ) {k q m : ℕ} (h : q + m = k)
    (rows cols : Fin k ↪o ℕ) (s : ℕ)
    (hprefix : ∀ i : Fin q,
      rows ⟨i.val, by omega⟩ = s + i.val ∧ cols ⟨i.val, by omega⟩ = s + i.val)
    (hgap : (∀ j : Fin m, s + q < rows ⟨q + j.val, by omega⟩) ∨
      (∀ j : Fin m, s + q < cols ⟨q + j.val, by omega⟩)) :
    jacobiMinor b rows cols = jacobiContinuant b s q *
      jacobiMinor b (suffixIndices h.le rows) (suffixIndices h.le cols) := by
  let e : Fin q ⊕ Fin m ≃ Fin k := finSumFinEquiv.trans (finCongr h)
  let A := (jacobiEntry b).submatrix rows cols
  let P := (jacobiEntry b).submatrix (intervalIndices s q) (intervalIndices s q)
  let Q := (jacobiEntry b).submatrix (suffixIndices h.le rows) (suffixIndices h.le cols)
  let B : Matrix (Fin q) (Fin m) ℝ[X] :=
    (jacobiEntry b).submatrix (intervalIndices s q) (suffixIndices h.le cols)
  let C : Matrix (Fin m) (Fin q) ℝ[X] :=
    (jacobiEntry b).submatrix (suffixIndices h.le rows) (intervalIndices s q)
  have hblocks : A.submatrix e e = Matrix.fromBlocks P B C Q := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · change jacobiEntry b (rows ⟨i.val, by omega⟩) (cols ⟨j.val, by omega⟩) =
        jacobiEntry b (s + i.val) (s + j.val)
      rw [(hprefix i).1, (hprefix j).2]
    · change jacobiEntry b (rows ⟨i.val, by omega⟩) (cols ⟨q + j.val, by omega⟩) =
        jacobiEntry b (s + i.val) (cols ⟨q + j.val, by omega⟩)
      rw [(hprefix i).1]
    · change jacobiEntry b (rows ⟨q + i.val, by omega⟩) (cols ⟨j.val, by omega⟩) =
        jacobiEntry b (rows ⟨q + i.val, by omega⟩) (s + j.val)
      rw [(hprefix j).2]
    · rfl
  change A.det = jacobiContinuant b s q * Q.det
  rw [← Matrix.det_submatrix_equiv_self e A, hblocks, ← jacobiMinor_interval]
  change (Matrix.fromBlocks P B C Q).det = P.det * Q.det
  rcases hgap with hrows | hcols
  · have hC : C = 0 := by
      apply Matrix.ext
      intro i j
      change jacobiEntry b (rows ⟨q + i.val, by omega⟩) (s + j.val) = 0
      exact jacobiEntry_zero b (Or.inr (by have := hrows i; omega))
    rw [hC, Matrix.det_fromBlocks_zero₂₁]
  · have hB : B = 0 := by
      apply Matrix.ext
      intro i j
      change jacobiEntry b (s + i.val) (cols ⟨q + j.val, by omega⟩) = 0
      exact jacobiEntry_zero b (Or.inl (by have := hcols j; omega))
    rw [hB, Matrix.det_fromBlocks_zero₁₂]

private def commonInitialStop {k : ℕ} (rows cols : Fin k ↪o ℕ) (s q : ℕ) : Prop :=
  q = k ∨ ∃ i : Fin k, i.val = q ∧ (rows i ≠ s + q ∨ cols i ≠ s + q)

private theorem exists_commonInitialStop {k : ℕ} (rows cols : Fin k ↪o ℕ) (s : ℕ) :
    ∃ q, commonInitialStop rows cols s q :=
  ⟨k, Or.inl rfl⟩

/-- The length of the common initial run of consecutive indices starting at `s`. -/
def commonInitialLength {k : ℕ} (rows cols : Fin k ↪o ℕ) (s : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_commonInitialStop rows cols s)

private theorem commonInitialLength_le {k : ℕ} (rows cols : Fin k ↪o ℕ) (s : ℕ) :
    commonInitialLength rows cols s ≤ k := by
  classical
  exact Nat.find_min' (exists_commonInitialStop rows cols s) (Or.inl rfl)

private theorem commonInitialLength_spec {k : ℕ} (rows cols : Fin k ↪o ℕ) (s : ℕ) :
    commonInitialStop rows cols s (commonInitialLength rows cols s) := by
  classical
  exact Nat.find_spec (exists_commonInitialStop rows cols s)

private theorem commonInitialLength_prefix {k : ℕ} (rows cols : Fin k ↪o ℕ) (s : ℕ)
    (i : Fin k) (hi : i.val < commonInitialLength rows cols s) :
    rows i = s + i.val ∧ cols i = s + i.val := by
  classical
  have h := Nat.find_min (exists_commonInitialStop rows cols s) hi
  exact ⟨not_not.mp (fun hr => h (Or.inr ⟨i, rfl, Or.inl hr⟩)),
    not_not.mp (fun hc => h (Or.inr ⟨i, rfl, Or.inr hc⟩))⟩

private theorem commonInitialLength_pos {k : ℕ} (rows cols : Fin (k + 1) ↪o ℕ)
    (h : rows 0 = cols 0) : 0 < commonInitialLength rows cols (rows 0) := by
  by_contra! hn
  have hzero : commonInitialLength rows cols (rows 0) = 0 := Nat.eq_zero_of_le_zero hn
  have hstop := commonInitialLength_spec rows cols (rows 0)
  rw [hzero] at hstop
  rcases hstop with he | ⟨i, hi, hgap⟩
  · omega
  · have hi0 : i = 0 := Fin.ext hi
    rcases hgap with hg | hg
    · exact hg (by simp [hi0])
    · exact hg (by simp [hi0, h])

private theorem commonInitialLength_gap {k : ℕ} (rows cols : Fin (k + 1) ↪o ℕ)
    (h : rows 0 = cols 0) :
    let s := rows 0
    let q := commonInitialLength rows cols s
    let m := k + 1 - q
    (∀ j : Fin m, s + q < rows ⟨q + j.val, by omega⟩) ∨
      (∀ j : Fin m, s + q < cols ⟨q + j.val, by omega⟩) := by
  dsimp only
  let q := commonInitialLength rows cols (rows 0)
  change (∀ j : Fin (k + 1 - q), rows 0 + q < rows ⟨q + j.val, by omega⟩) ∨
    (∀ j : Fin (k + 1 - q), rows 0 + q < cols ⟨q + j.val, by omega⟩)
  have hq := commonInitialLength_pos rows cols h
  have hqle := commonInitialLength_le rows cols (rows 0)
  have hstop := commonInitialLength_spec rows cols (rows 0)
  rcases hstop with hfull | ⟨i, hi, hskip⟩
  · exact Or.inl (fun j => Fin.elim0 (Fin.cast (by change q = k + 1 at hfull; omega) j))
  let previous : Fin (k + 1) := ⟨q - 1, by omega⟩
  have hprevious := commonInitialLength_prefix rows cols (rows 0) previous (by
    change q - 1 < q
    change 0 < q at hq
    omega)
  have hlt : previous < i := by
    change q - 1 < i.val
    change i.val = q at hi
    change 0 < q at hq
    omega
  have hrow := rows.strictMono hlt
  have hcol := cols.strictMono hlt
  rw [hprevious.1] at hrow
  rw [hprevious.2] at hcol
  change rows 0 + (q - 1) < rows i at hrow
  change rows 0 + (q - 1) < cols i at hcol
  rcases hskip with hr | hc
  · left
    intro j
    have hj : i ≤ (⟨q + j.val, by omega⟩ : Fin (k + 1)) := by
      change i.val ≤ q + j.val
      change i.val = q at hi
      omega
    have hj' := rows.monotone hj
    change rows i ≠ rows 0 + q at hr
    omega
  · right
    intro j
    have hj : i ≤ (⟨q + j.val, by omega⟩ : Fin (k + 1)) := by
      change i.val ≤ q + j.val
      change i.val = q at hi
      omega
    have hj' := cols.monotone hj
    change cols i ≠ rows 0 + q at hc
    omega

/-- Evaluate the minor by peeling forced entries or maximal common initial
intervals. The empty minor has value one. -/
def jacobiPeel (b : ℕ → ℝ) {k : ℕ} (rows cols : Fin k ↪o ℕ) : ℝ[X] :=
  match k, rows, cols with
  | 0, _, _ => 1
  | k + 1, rows, cols =>
    if hupper : rows 0 < cols 0 then
      if cols 0 = rows 0 + 1 then
        jacobiPeel b ((Fin.succOrderEmb k).trans rows) ((Fin.succOrderEmb k).trans cols)
      else 0
    else if hlower : cols 0 < rows 0 then
      if rows 0 = cols 0 + 1 then X * C (b (rows 0)) *
        jacobiPeel b ((Fin.succOrderEmb k).trans rows) ((Fin.succOrderEmb k).trans cols)
      else 0
    else
      let q := commonInitialLength rows cols (rows 0)
      let m := k + 1 - q
      have hq : 0 < q := commonInitialLength_pos rows cols (by omega)
      have hle : q ≤ k + 1 := commonInitialLength_le rows cols (rows 0)
      have hsplit : q + m = k + 1 := by dsimp [m]; omega
      jacobiContinuant b (rows 0) q *
        jacobiPeel b (suffixIndices hsplit.le rows) (suffixIndices hsplit.le cols)
termination_by k
decreasing_by all_goals omega

/-- The peeling recursion computes the oriented tridiagonal minor exactly. -/
theorem jacobiMinor_eq_peel (b : ℕ → ℝ) {k : ℕ} (rows cols : Fin k ↪o ℕ) :
    jacobiMinor b rows cols = jacobiPeel b rows cols := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [jacobiMinor, jacobiPeel]
    | succ k =>
      rw [jacobiPeel]
      split
      · rename_i h
        rw [jacobiMinor_peel_upper b rows cols h]
        split
        · exact ih k (by omega) _ _
        · rfl
      · rename_i hupper
        split
        · rename_i hlower
          rw [jacobiMinor_peel_lower b rows cols hlower]
          split
          · rw [ih k (by omega)]
          · rfl
        · rename_i hlower
          have hheads : rows 0 = cols 0 := by omega
          let q := commonInitialLength rows cols (rows 0)
          have hq : 0 < q := commonInitialLength_pos rows cols hheads
          have hqle : q ≤ k + 1 := commonInitialLength_le rows cols (rows 0)
          have hsplit : q + (k + 1 - q) = k + 1 := by omega
          rw [jacobiMinor_peel_interval b hsplit rows cols (rows 0)]
          · rw [ih (k + 1 - q) (by omega)]
          · intro i
            exact commonInitialLength_prefix rows cols (rows 0) ⟨i.val, by omega⟩ i.isLt
          · exact commonInitialLength_gap rows cols hheads

end D5.S3.Combinatorics.Hankel.ContinuousNarayana
