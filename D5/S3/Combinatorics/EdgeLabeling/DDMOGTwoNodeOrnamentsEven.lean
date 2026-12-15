/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnamentsEven
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnamentsEven
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Minimum cycle count at lengths congruent to two modulo four with two unshifted attachment nodes. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.SplitIfs
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
import D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments

/-! The even-length case of the two-node ornament problem for cycle lengths
congruent to two modulo four (Question 1.9 of arXiv:2611.10196v1). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnamentsEven

open scoped BigOperators

namespace Zigzag

private def forward {m : ℕ} (i : Fin m) : Fin m :=
  ⟨if i.val < m / 2 then 2 * i.val + 1 else 2 * (m - 1 - i.val), by
    have hi := i.isLt
    split <;> omega⟩

private def backward {m : ℕ} (x : Fin m) : Fin m :=
  ⟨if x.val % 2 = 1 then x.val / 2 else m - 1 - x.val / 2, by
    have hx := x.isLt
    split <;> omega⟩

private theorem forward_val {m : ℕ} (i : Fin m) :
    (forward i).val = if i.val < m / 2 then 2 * i.val + 1 else 2 * (m - 1 - i.val) :=
  rfl

private theorem backward_val {m : ℕ} (x : Fin m) :
    (backward x).val = if x.val % 2 = 1 then x.val / 2 else m - 1 - x.val / 2 :=
  rfl

/-- The odd offsets in increasing order, followed by the even offsets in
decreasing order. Putting zero last rotates the zero-first cyclic zigzag. -/
private def zigzag (m : ℕ) : Equiv.Perm (Fin m) where
  toFun := forward
  invFun := backward
  left_inv i := by
    have hi := i.isLt
    apply Fin.ext
    simp only [backward_val, forward_val]
    by_cases h : i.val < m / 2
    · simp only [if_pos h]
      rw [if_pos (show (2 * i.val + 1) % 2 = 1 by omega)]
      omega
    · simp only [if_neg h]
      rw [if_neg (show (2 * (m - 1 - i.val)) % 2 ≠ 1 by omega)]
      omega
  right_inv x := by
    have hx := x.isLt
    have hdiv := Nat.div_add_mod x.val 2
    apply Fin.ext
    simp only [forward_val, backward_val]
    by_cases h : x.val % 2 = 1
    · simp only [if_pos h]
      rw [if_pos (show x.val / 2 < m / 2 by omega)]
      omega
    · simp only [if_neg h]
      rw [if_neg (show ¬ m - 1 - x.val / 2 < m / 2 by omega)]
      omega

private theorem zigzag_val {m : ℕ} (i : Fin m) :
    (zigzag m i).val = if i.val < m / 2 then 2 * i.val + 1 else 2 * (m - 1 - i.val) :=
  forward_val i

private theorem rotate_val {m : ℕ} (i : Fin m) :
    (finRotate m i).val = if i.val + 1 = m then 0 else i.val + 1 := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    have hlast : i = Fin.last n ↔ i.val + 1 = n + 1 := by
      rw [Fin.ext_iff, Fin.val_last]
      omega
    simp only [coe_finRotate, hlast]

/-- The current offset minus the next offset in cyclic order. -/
private def successorDifference {m : ℕ} (i : Fin m) : ℤ :=
  ((zigzag m i).val : ℤ) - ((zigzag m (finRotate m i)).val : ℤ)

/-- At the turn, the step is positive for even size and negative for odd size. -/
private theorem successorDifference_eq {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    successorDifference i =
      if i.val + 1 = m then -1
      else if i.val + 1 < m / 2 then -2
      else if i.val + 1 = m / 2 then (if m % 2 = 0 then 1 else -1)
      else 2 := by
  have hi := i.isLt
  simp only [successorDifference, zigzag_val, rotate_val]
  by_cases hlast : i.val + 1 = m
  · have hcurrent : ¬ i.val < m / 2 := by omega
    have hfirst : 0 < m / 2 := by omega
    simp only [if_pos hlast, if_neg hcurrent, if_pos hfirst]
    omega
  · simp only [if_neg hlast]
    by_cases hascending : i.val + 1 < m / 2
    · have hcurrent : i.val < m / 2 := by omega
      simp only [if_pos hascending, if_pos hcurrent]
      omega
    · by_cases hturn : i.val + 1 = m / 2
      · have hcurrent : i.val < m / 2 := by omega
        have hdiv := Nat.div_add_mod m 2
        simp only [if_neg hascending, if_pos hturn, if_pos hcurrent]
        split <;> omega
      · have hcurrent : ¬ i.val < m / 2 := by omega
        simp only [if_neg hascending, if_neg hturn, if_neg hcurrent]
        omega

private def successorMagnitude {m : ℕ} (i : Fin m) : ℕ :=
  (successorDifference i).natAbs

private theorem successorMagnitude_eq {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    successorMagnitude i =
      if i.val + 1 = m ∨ i.val + 1 = m / 2 then 1 else 2 := by
  unfold successorMagnitude
  rw [successorDifference_eq hm]
  by_cases hlast : i.val + 1 = m
  · simp only [if_pos hlast, if_pos (Or.inl hlast : i.val + 1 = m ∨ i.val + 1 = m / 2)] <;>
      rfl
  · by_cases hturn : i.val + 1 = m / 2
    · have hascending : ¬ i.val + 1 < m / 2 := by omega
      simp only [if_neg hlast, if_neg hascending, if_pos hturn,
        if_pos (Or.inr hturn : i.val + 1 = m ∨ i.val + 1 = m / 2)]
      split <;> rfl
    · simp only [if_neg hlast, if_neg hturn, if_neg (not_or.mpr ⟨hlast, hturn⟩)]
      split <;> rfl

/-- Both magnitudes occur for every odd or even size at least three. -/
private theorem range_successorMagnitude {m : ℕ} (hm : 3 ≤ m) :
    Set.range (successorMagnitude (m := m)) = {1, 2} := by
  have hm' : 2 ≤ m := by omega
  apply Set.ext
  intro d
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    rw [successorMagnitude_eq hm']
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨m - 1, by omega⟩, ?_⟩
      rw [successorMagnitude_eq hm']
      exact if_pos (Or.inl (by change m - 1 + 1 = m; omega))
    · refine ⟨⟨m - 2, by omega⟩, ?_⟩
      rw [successorMagnitude_eq hm']
      exact if_neg (by change ¬ (m - 2 + 1 = m ∨ m - 2 + 1 = m / 2); omega)

end Zigzag

namespace Interleave

open DDMOGThreeNodeOrnaments Zigzag

/-- Position `2j` in a cycle of length `2m`. -/
private def evenPos {m : ℕ} (j : Fin m) : Fin (2 * m) :=
  ⟨2 * j.val, by have hj := j.isLt; omega⟩

/-- Position `2j + 1`, immediately after `evenPos j`. -/
private def oddPos {m : ℕ} (j : Fin m) : Fin (2 * m) :=
  ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩

private theorem evenPos_val {m : ℕ} (j : Fin m) :
    (evenPos j).val = 2 * j.val := rfl

private theorem oddPos_val {m : ℕ} (j : Fin m) :
    (oddPos j).val = 2 * j.val + 1 := rfl

private theorem rev_oddPos {m : ℕ} (j : Fin m) :
    (oddPos j).rev = evenPos j.rev := by
  apply Fin.ext
  simp only [Fin.val_rev, oddPos_val, evenPos_val]
  have hj := j.isLt
  omega

private theorem rev_evenPos {m : ℕ} (j : Fin m) :
    (evenPos j).rev = oddPos j.rev := by
  apply Fin.rev_eq_iff.mpr
  simpa only [Fin.rev_rev] using (rev_oddPos j.rev).symm

private def parityIndex {m : ℕ} (i : Fin (2 * m)) : Fin m :=
  ⟨i.val / 2, by have hi := i.isLt; omega⟩

/-- The first copy indexes even positions and the second their reflections. -/
private def positions (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := Sum.elim evenPos (fun j => (evenPos j).rev)
  invFun i :=
    if i.val % 2 = 0 then Sum.inl (parityIndex i)
    else Sum.inr (parityIndex i.rev)
  left_inv := by
    intro j
    cases j with
    | inl j =>
      change (if (evenPos j).val % 2 = 0 then Sum.inl (parityIndex (evenPos j))
        else Sum.inr (parityIndex (evenPos j).rev)) = Sum.inl j
      rw [if_pos (by rw [evenPos_val]; omega)]
      apply congrArg Sum.inl
      apply Fin.ext
      change (2 * j.val) / 2 = j.val
      omega
    | inr j =>
      change (if (evenPos j).rev.val % 2 = 0 then
        Sum.inl (parityIndex (evenPos j).rev)
        else Sum.inr (parityIndex (evenPos j).rev.rev)) = Sum.inr j
      have hj := j.isLt
      rw [if_neg (by simp only [Fin.val_rev, evenPos_val]; omega), Fin.rev_rev]
      apply congrArg Sum.inr
      apply Fin.ext
      change (2 * j.val) / 2 = j.val
      omega
  right_inv := by
    intro i
    have hi := i.isLt
    by_cases h : i.val % 2 = 0
    · simp only [if_pos h, Sum.elim_inl]
      apply Fin.ext
      change 2 * (i.val / 2) = i.val
      omega
    · simp only [if_neg h, Sum.elim_inr]
      apply Fin.ext
      simp only [Fin.val_rev, evenPos_val]
      change 2 * m - (2 * ((2 * m - (i.val + 1)) / 2) + 1) = i.val
      omega

/-- Put the zigzag in the lower half of the offsets at even positions.
Reflect these positions and add `m` for the upper half. -/
private def interleave (m : ℕ) : Equiv.Perm (Fin (2 * m)) :=
  ((positions m).symm.trans (Equiv.sumCongr (zigzag m) (zigzag m))).trans
    (finSumFinEquiv.trans (finCongr (by omega : m + m = 2 * m)))

@[local simp] private theorem interleave_even {m : ℕ} (j : Fin m) :
    (interleave m (evenPos j)).val = (zigzag m j).val := by
  have h : (positions m).symm (evenPos j) = Sum.inl j :=
    (positions m).symm_apply_apply (Sum.inl j)
  unfold interleave
  simp only [Equiv.trans_apply, h] <;> rfl

@[local simp] private theorem interleave_reflected_even {m : ℕ} (j : Fin m) :
    (interleave m (evenPos j).rev).val = m + (zigzag m j).val := by
  have h : (positions m).symm (evenPos j).rev = Sum.inr j :=
    (positions m).symm_apply_apply (Sum.inr j)
  unfold interleave
  simp only [Equiv.trans_apply, h] <;> rfl

private theorem rotate_val {L : ℕ} (i : Fin L) :
    (finRotate L i).val = if i.val + 1 = L then 0 else i.val + 1 := by
  cases L with
  | zero => exact i.elim0
  | succ L =>
    have hlast : i = Fin.last L ↔ i.val + 1 = L + 1 := by
      rw [Fin.ext_iff, Fin.val_last]
      omega
    simp only [coe_finRotate, hlast]

private theorem rotate_rev_rotate {L : ℕ} (i : Fin L) :
    finRotate L (finRotate L i).rev = i.rev := by
  apply Fin.ext
  have hi := i.isLt
  simp only [rotate_val, Fin.val_rev]
  split_ifs <;> omega

private theorem prev_rev {L : ℕ} (i : Fin L) :
    (finRotate L).symm i.rev = (finRotate L i).rev :=
  (finRotate L).symm_apply_eq.mpr (rotate_rev_rotate i).symm

private theorem next_rev {L : ℕ} (i : Fin L) :
    finRotate L i.rev = ((finRotate L).symm i).rev := by
  simpa only [Equiv.apply_symm_apply] using rotate_rev_rotate ((finRotate L).symm i)

private theorem next_even {m : ℕ} (j : Fin m) :
    finRotate (2 * m) (evenPos j) = oddPos j := by
  apply Fin.ext
  rw [rotate_val, evenPos_val, oddPos_val]
  have hj := j.isLt
  rw [if_neg (by omega)]

private theorem next_odd {m : ℕ} (j : Fin m) :
    finRotate (2 * m) (oddPos j) = evenPos (finRotate m j) := by
  apply Fin.ext
  have hj := j.isLt
  rw [rotate_val, oddPos_val, evenPos_val, rotate_val]
  by_cases h : j.val + 1 = m
  · have hdouble : 2 * j.val + 1 + 1 = 2 * m := by omega
    rw [ite_eq_left hdouble, ite_eq_left h, Nat.mul_zero]
  · have hdouble : 2 * j.val + 1 + 1 ≠ 2 * m := by omega
    rw [ite_eq_right hdouble, ite_eq_right h]
    omega

/-- At an odd position the predecessor is even `j` and the successor is
even `j+1` in cyclic order. The difference has the repository's orientation. -/
private theorem cycleWeight_odd {m : ℕ} (j : Fin m) :
    cycleWeight (interleave m) (oddPos j) = successorDifference j := by
  have hprev : (finRotate (2 * m)).symm (oddPos j) = evenPos j :=
    (finRotate (2 * m)).symm_apply_eq.mpr (next_even j).symm
  simp only [cycleWeight, hprev, next_odd, interleave_even, successorDifference]

private theorem cycleWeight_reflected_odd {m : ℕ} (j : Fin m) :
    cycleWeight (interleave m) (oddPos j).rev = -successorDifference j := by
  have hprev : (finRotate (2 * m)).symm (oddPos j) = evenPos j :=
    (finRotate (2 * m)).symm_apply_eq.mpr (next_even j).symm
  simp only [cycleWeight, prev_rev, next_rev, next_odd, hprev, interleave_reflected_even,
    successorDifference, Nat.cast_add]
  omega

private theorem cycleWeight_even {m : ℕ} (j : Fin m) :
    cycleWeight (interleave m) (evenPos j) = -successorDifference j.rev := by
  simpa only [rev_oddPos, Fin.rev_rev] using cycleWeight_reflected_odd j.rev

private theorem cycleWeight_reflection {m : ℕ} (i : Fin (2 * m)) :
    cycleWeight (interleave m) i.rev = -cycleWeight (interleave m) i := by
  obtain ⟨j | j, rfl⟩ := (positions m).surjective i
  · change cycleWeight (interleave m) (evenPos j).rev =
      -cycleWeight (interleave m) (evenPos j)
    rw [rev_evenPos, cycleWeight_odd, cycleWeight_even, neg_neg]
  · change cycleWeight (interleave m) (evenPos j).rev.rev =
      -cycleWeight (interleave m) (evenPos j).rev
    rw [Fin.rev_rev, rev_evenPos, cycleWeight_even, cycleWeight_odd]

/-- The interleaved cycle as a single row in the repository's offset model. -/
private def singleOffset (m : ℕ) : Fin 1 × Fin (2 * m) ≃ Fin (1 * (2 * m)) :=
  (Equiv.prodCongr (Equiv.refl _) (interleave m)).trans finProdFinEquiv

private theorem rowWeight_single {m : ℕ} (i : Fin (2 * m)) :
    rowWeight (singleOffset m) (0, i) = cycleWeight (interleave m) i := by
  simp [rowWeight, cycleWeight, singleOffset, finProdFinEquiv_apply_val]

private theorem rowWeight_single_odd {m : ℕ} (j : Fin m) :
    rowWeight (singleOffset m) (0, oddPos j) = successorDifference j := by
  rw [rowWeight_single, cycleWeight_odd]

private theorem rowWeight_single_reflection {m : ℕ} (i : Fin (2 * m)) :
    rowWeight (singleOffset m) (0, i.rev) = -rowWeight (singleOffset m) (0, i) := by
  rw [rowWeight_single, rowWeight_single, cycleWeight_reflection]

/-- The count of positions carrying a specified signed weight. -/
private def signedCount {L : ℕ} (w : Fin L → ℤ) (d : ℤ) : ℕ :=
  ∑ i, if w i = d then 1 else 0

private theorem signedCount_reflection {L : ℕ} {w v : Fin L → ℤ}
    (h : ∀ i, w i.rev = -v i) (d : ℤ) : signedCount w d = signedCount v (-d) := by
  unfold signedCount
  calc
    (∑ i, if w i = d then 1 else 0) = ∑ i : Fin L, if w i.rev = d then 1 else 0 :=
      (Fin.revPerm.sum_comp Finset.univ (fun i => if w i = d then 1 else 0)
        (by intro i _; exact Finset.mem_univ i)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hd : -v i = d ↔ v i = -d := by omega
      simp only [h, hd]

/-- Reflection exchanges the two signed classes at every magnitude, even when
the zigzag steps on the odd positions alone have unequal signed counts. -/
private theorem signedCount_single_opposite {m : ℕ} (d : ℤ) :
    signedCount (fun i => rowWeight (singleOffset m) (0, i)) d =
      signedCount (fun i => rowWeight (singleOffset m) (0, i)) (-d) :=
  signedCount_reflection rowWeight_single_reflection d

/-- Keep the interleaved order in row zero and reverse it in row one.
The second row receives offsets larger by a full cycle length. -/
private def doubleOffset (m : ℕ) : Fin 2 × Fin (2 * m) ≃ Fin (2 * (2 * m)) :=
  (Equiv.prodCongrRight fun r : Fin 2 =>
    (if r = 0 then Equiv.refl _ else Fin.revPerm).trans (interleave m)).trans finProdFinEquiv

@[local simp] private theorem doubleOffset_first_val {m : ℕ} (i : Fin (2 * m)) :
    (doubleOffset m (0, i)).val = (interleave m i).val := by
  simp [doubleOffset, finProdFinEquiv_apply_val]

@[local simp] private theorem doubleOffset_second_val {m : ℕ} (i : Fin (2 * m)) :
    (doubleOffset m (1, i)).val = (interleave m i.rev).val + 2 * m := by
  simp [doubleOffset, finProdFinEquiv_apply_val, show (1 : Fin 2) ≠ 0 by decide,
    show (1 : Fin 2).val = 1 by rfl]

private theorem rowWeight_double_first {m : ℕ} (i : Fin (2 * m)) :
    rowWeight (doubleOffset m) (0, i) = rowWeight (singleOffset m) (0, i) := by
  rw [rowWeight_single]
  simp only [rowWeight, cycleWeight, doubleOffset_first_val]

private theorem rowWeight_double_second {m : ℕ} (i : Fin (2 * m)) :
    rowWeight (doubleOffset m) (1, i.rev) = -rowWeight (doubleOffset m) (0, i) := by
  simp only [rowWeight, cycleWeight, prev_rev, next_rev, Fin.rev_rev,
    doubleOffset_first_val, doubleOffset_second_val, Nat.cast_add]
  omega

private theorem label_double_second {m : ℕ} (n : ℕ) (i : Fin (2 * m)) :
    label n (doubleOffset m) (1, i.rev) = label n (doubleOffset m) (0, i) + 2 * m := by
  simp only [label, doubleOffset_first_val, doubleOffset_second_val, Fin.rev_rev]
  omega

private theorem signedCount_double_first_opposite {m : ℕ} (d : ℤ) :
    signedCount (fun i => rowWeight (doubleOffset m) (0, i)) d =
      signedCount (fun i => rowWeight (doubleOffset m) (0, i)) (-d) := by
  simpa only [rowWeight_double_first] using signedCount_single_opposite (m := m) d

end Interleave

namespace DoubleRows

open DDMOGThreeNodeOrnaments Zigzag Interleave

private theorem sum_double_rows {m : ℕ} (f : Fin 2 × Fin (2 * m) → ℤ) :
    (∑ v, f v) = (∑ i, f (0, i)) + ∑ i : Fin (2 * m), f (1, i.rev) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  exact congrArg ((∑ i, f (0, i)) + ·)
    (Fin.revPerm.sum_comp Finset.univ (fun i => f (1, i))
      (fun i _ => Finset.mem_univ i)).symm

/-- Reversing the second row exchanges the signed classes. The uniform label
shift of that row contributes equally to both classes. -/
private theorem balanced_doubleOffset (n m : ℕ) :
    Balanced n (doubleOffset m) (rowWeight (doubleOffset m)) := by
  rw [balanced_iff_baseContribution_zero]
  intro k
  let w (i : Fin (2 * m)) : ℤ := rowWeight (doubleOffset m) (0, i)
  let a (i : Fin (2 * m)) : ℤ := label n (doubleOffset m) (0, i)
  let shift : ℤ := ((2 * m : ℕ) : ℤ)
  let firstSum (d : ℤ) : ℤ := ∑ i, if w i = d then a i else 0
  let count (d : ℤ) : ℤ := ∑ i, if w i = d then 1 else 0
  have weight_second (i : Fin (2 * m)) :
      rowWeight (doubleOffset m) (1, i.rev) = -w i :=
    rowWeight_double_second i
  have label_second (i : Fin (2 * m)) :
      (label n (doubleOffset m) (1, i.rev) : ℤ) = a i + shift := by
    rw [label_double_second, Nat.cast_add]
  have sum_both (d : ℤ) :
      (∑ v, if rowWeight (doubleOffset m) v = d then
        (label n (doubleOffset m) v : ℤ) else 0) =
        firstSum d + (firstSum (-d) + shift * count (-d)) := by
    rw [sum_double_rows]
    apply congrArg (firstSum d + ·)
    have neg_eq (x : ℤ) : -x = d ↔ x = -d := by omega
    simp only [weight_second, label_second, neg_eq]
    calc
      (∑ i, if w i = -d then a i + shift else 0) =
          ∑ i, ((if w i = -d then a i else 0) +
            shift * (if w i = -d then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : w i = -d <;> simp [hi]
      _ = firstSum (-d) + shift * count (-d) := by
        simp only [firstSum, count, Finset.mul_sum, Finset.sum_add_distrib]
  have cast_count (d : ℤ) : (signedCount w d : ℤ) = count d := by
    simp only [signedCount, count, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have count_opposite (d : ℤ) : count d = count (-d) := by
    rw [← cast_count d, ← cast_count (-d)]
    exact congrArg (fun c : ℕ => (c : ℤ))
      (signedCount_double_first_opposite (m := m) d)
  simp only [baseContribution, positive, negative, Nat.cast_sum, Finset.sum_filter,
    Nat.cast_ite, Nat.cast_zero, sum_both, neg_neg]
  rw [count_opposite (k : ℤ), sub_eq_zero]
  ac_rfl

/-- The two rows realize exactly the two zigzag step magnitudes. -/
private theorem magnitudes_doubleOffset {m : ℕ} (hm : 3 ≤ m) :
    magnitudes (rowWeight (doubleOffset m)) = {1, 2} := by
  have first_odd (j : Fin m) :
      rowWeight (doubleOffset m) (0, oddPos j) = successorDifference j := by
    rw [rowWeight_double_first, rowWeight_single_odd]
  have first (i : Fin (2 * m)) :
      (rowWeight (doubleOffset m) (0, i)).natAbs ∈
        Set.range (successorMagnitude (m := m)) := by
    obtain ⟨j | j, rfl⟩ := (positions m).surjective i
    · change ∃ k : Fin m,
        successorMagnitude k = (rowWeight (doubleOffset m) (0, evenPos j)).natAbs
      exact ⟨j.rev, by
        simp only [rowWeight_double_first, rowWeight_single, cycleWeight_even,
          Int.natAbs_neg, successorMagnitude]⟩
    · change ∃ k : Fin m,
        successorMagnitude k = (rowWeight (doubleOffset m) (0, (evenPos j).rev)).natAbs
      exact ⟨j.rev, by simp only [rev_evenPos, first_odd, successorMagnitude]⟩
  ext k
  simp only [magnitudes, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨r, i⟩, rfl⟩
    have h : (rowWeight (doubleOffset m) (r, i)).natAbs ∈
        Set.range (successorMagnitude (m := m)) := by
      have hr : r.val = 0 ∨ r.val = 1 := by
        have hrLt := r.isLt
        omega
      rcases hr with hr | hr
      · have hzero : r = 0 := Fin.ext hr
        rw [hzero]
        exact first i
      · have hone : r = 1 := Fin.ext hr
        have reflected := rowWeight_double_second i.rev
        rw [Fin.rev_rev] at reflected
        rw [hone, reflected, Int.natAbs_neg]
        exact first i.rev
    rw [range_successorMagnitude hm] at h
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
  · intro hk
    have h : k ∈ Set.range (successorMagnitude (m := m)) := by
      rw [range_successorMagnitude hm]
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hk
    obtain ⟨j, hj⟩ := h
    exact ⟨(0, oddPos j), by simpa only [first_odd, successorMagnitude] using hj⟩

end DoubleRows

open AceskaLortRippergerSparsest14 DDMOGThreeNodeOrnaments DDMOGTwoNodeOrnaments
open Interleave DoubleRows

/-- The two interleaved rows attach to the edgeless base of order two. -/
private theorem twoNodeLengths_double {m : ℕ} (hm : 3 ≤ m) :
    2 * m ∈ twoNodeLengths 2 := by
  have hL : 3 ≤ 2 * m := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  have hmag := magnitudes_doubleOffset hm
  have hfit (v : WeightedSum.Positions 2 (2 * m)) :
      0 < (rowWeight (doubleOffset m) v).natAbs ∧
        (rowWeight (doubleOffset m) v).natAbs ≤ 2 := by
    have hv : (rowWeight (doubleOffset m) v).natAbs ∈
        magnitudes (rowWeight (doubleOffset m)) :=
      Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    rw [hmag] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    omega
  have hcard : (magnitudes (rowWeight (doubleOffset m))).card = 2 := by
    rw [hmag]
    decide
  let G : Digraph (Fin 2) := ⊥
  let g (i : Fin 2) : ℤ := i.val + 1
  have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
  have hg : IsDDMLabeling G g := edgeless_ddm 2
  have hl : WeightedSum.CycleLabelAt 2 (Fintype.card (Fin 2)) (oneBased (doubleOffset m)) := by
    rw [Fintype.card_fin]
    exact (cycleLabelAt_iff hL 2 (doubleOffset m)).mpr
      ⟨hfit, balanced_doubleOffset 2 m, hcard⟩
  obtain ⟨h, hh⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mp ⟨_, hl⟩
  exact ⟨hL, Fin 2, inferInstance, G, g, h, hG, hg, hh⟩

/-- The minimum cycle count is two when the half-length is odd and at least three. -/
theorem twoNode_even_minimum_count {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    IsLeast {p : ℕ | 2 * m ∈ twoNodeLengths p} 2 := by
  refine ⟨twoNodeLengths_double hm, ?_⟩
  intro p hp
  by_contra! hsmall
  change 2 * m ∈ twoNodeLengths p at hp
  obtain ⟨hL, V, _, G, g, h, hG, hg, ha⟩ := hp
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨o, ho⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, ha⟩
  obtain ⟨e, rfl⟩ := exists_oneBased ho.1
  obtain ⟨hfit, hbal, hcard⟩ := (cycleLabelAt_iff hL _ e).mp ho
  have hp01 : p = 0 ∨ p = 1 := by omega
  rcases hp01 with rfl | rfl
  · have hempty : magnitudes (rowWeight e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨v, _, _⟩ := Finset.mem_image.mp hk
      exact v.1.elim0
    simp [hempty] at hcard
  · have hEven := even_label_sum_of_balanced e (rowWeight e) (fun v => (hfit v).1) hbal
    have htri : (2 * m) * (2 * m + 1) / 2 = m * (2 * m + 1) := by
      rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp only [one_mul, htri] at hEven
    obtain ⟨t, ht⟩ := hEven
    obtain ⟨k, hk⟩ := hodd
    have hsum : (2 * m) * Fintype.card V + m * (2 * m + 1) =
        2 * (m * Fintype.card V + m * m + k) + 1 := by
      calc
        _ = 2 * (m * Fintype.card V + m * m) + m := by ring
        _ = _ := by omega
    rw [hsum] at ht
    omega

end D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnamentsEven
