/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed diagonal cancellation across the seam of a cyclic ladder. -/

import D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadderRows

/-!
# Signed diagonal cancellation

For the codimension-four cut complex, a normalized triangle cochain gives a
table indexed by a forward diagonal and a third column. The identities imposed
on that table here are the endpoint zeros, the disjoint-diagonal skew relation,
and equality of the evaluations of a triangle along two meeting diagonals.

The proof pairs opposite entries of the two-dimensional cyclic difference
sum. At a seam that reverses the propagated diagonal labels, the sole
unpaired contribution has coefficient one. The argument applies with any
additive commutative coefficient group.
-/

set_option autoImplicit false

open scoped BigOperators

namespace BipartiteLadder

variable {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]

private def columnDiff (f : Fin n → A) (j : Fin n) : A :=
  f (next j) - f j

private theorem sum_columnDiff (f : Fin n → A) : ∑ j, columnDiff f j = 0 := by
  simp only [columnDiff, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f)

omit [NeZero n] in
private theorem sum_over_upper_triangle (K : Fin n → Fin n → A) (hd : ∀ i, K i i = 0) :
    ∑ i, ∑ j, K i j = ∑ i, ∑ j, if i < j then K i j + K j i else 0 := by
  calc
    ∑ i, ∑ j, K i j =
        ∑ i, ∑ j, ((if i < j then K i j else 0) + (if j < i then K i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, not_lt_of_ge hij.le]
      · simp [hd]
      · simp [hji, not_lt_of_ge hji.le]
    _ = (∑ i, ∑ j, if i < j then K i j else 0) +
        (∑ j, ∑ i, if i < j then K j i else 0) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by
      rw [Finset.sum_comm (f := fun j i => if i < j then K j i else 0)]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp_all

private def diagonalRow (i : Fin n) (b : Bool) : Bool :=
  if i.val % 2 = 0 then b else !b

private theorem next_eq_zero_iff (i : Fin n) :
    next i = 0 ↔ i.val + 1 = n := by
  have hz : (0 : Fin n).val = 0 := by simp
  constructor
  · intro h
    have := next_index i
    rw [h, hz] at this
    omega
  · intro h
    apply Fin.ext
    rw [hz]
    have := next_index i
    have := (next i).isLt
    omega

private theorem next_next_ne (hn : 3 ≤ n) (i : Fin n) : next (next i) ≠ i := by
  intro h
  have hi := next_index i
  have hj := next_index (next i)
  rw [h] at hj
  omega

/-- The labels propagated by the two forward diagonals agree across every
interior boundary and exchange across the seam when (n+t) is odd. -/
private theorem diagonal_nonadj (hn : 3 ≤ n) (twisted : Bool)
    (hOdd : ¬ Allowed n twisted) (i : Fin n) (b : Bool) :
    ¬ (rowGraph n twisted (by omega)).Adj
      (i, diagonalRow i b) (next i, diagonalRow (next i) (if next i = 0 then !b else b)) := by
  change ¬ ((next i = i ∧ _) ∨
    (next i = next i ∧ diagonalRow (next i) (if next i = 0 then !b else b) =
      (if i.val + 1 = n ∧ twisted = true then !diagonalRow i b else diagonalRow i b)) ∨
    (i = next (next i) ∧ _))
  simp only [next_ne (by omega : 2 ≤ n) i, false_and, false_or, true_and,
    (next_next_ne hn i).symm, or_false]
  by_cases hs : next i = 0
  · have hw := (next_eq_zero_iff i).mp hs
    cases twisted
    · have hp : i.val % 2 = 0 := by simp [Allowed] at hOdd; omega
      cases b <;> simp [hs, hw, hp, diagonalRow]
    · have hp : i.val % 2 ≠ 0 := by simp [Allowed] at hOdd; omega
      cases b <;> simp [hs, hw, hp, diagonalRow]
  · have hw : i.val + 1 ≠ n := fun h => hs ((next_eq_zero_iff i).mpr h)
    have hi : (next i).val = i.val + 1 := by have := next_index i; omega
    by_cases hp : i.val % 2 = 0
    · have hq : (next i).val % 2 ≠ 0 := by omega
      cases b <;> simp [hs, hw, hp, hq, diagonalRow]
    · have hq : (next i).val % 2 = 0 := by omega
      cases b <;> simp [hs, hw, hp, hq, diagonalRow]

private theorem seam_difference_zero (hn : 3 ≤ n) (F : Fin n → Bool → Fin n → A)
    (hzero : ∀ i b, F i b i = 0 ∧ F i b (next i) = 0)
    (hskew : ∀ i j, i ≠ j → next i ≠ j → next j ≠ i →
      columnDiff (F i true) j + columnDiff (F j true) i = 0)
    (hmeet : ∀ i b, F i b (next (next i)) = F (next i) (if next i = 0 then !b else b) i) :
    F 0 true (prev 0) = F 0 false (prev 0) := by
  let last : Fin n := prev 0
  have hlast : next last = 0 := next_prev 0
  have hlastPos : 0 < last := by
    have h := (next_eq_zero_iff last).mp hlast
    change (0 : Fin n).val < last.val
    simp only [Fin.val_zero]
    omega
  let K (i j : Fin n) := columnDiff (F i true) j
  have hdiag (i : Fin n) : K i i = 0 := by
    simp [K, columnDiff, (hzero i true).1, (hzero i true).2]
  have hpairs (i j : Fin n) (hij : i < j) (hne : (i, j) ≠ (0, last)) :
      K i j + K j i = 0 := by
    by_cases hf : next i = j
    · have hz : next i ≠ 0 := by rw [hf]; exact (Fin.zero_le i).trans_lt hij |>.ne'
      have hm := hmeet i true
      simp only [ite_eq_right hz] at hm
      simp [K, columnDiff, ← hf, (hzero i true).2, (hzero (next i) true).1, hm]
    · have hb : next j ≠ i := by
        intro h
        have hlt : i.val < j.val := hij
        rcases next_index j with hs | ⟨hs, _⟩
        · rw [h] at hs
          omega
        · rw [h] at hs
          have hi : i = 0 := Fin.ext (by simpa using hs)
          have hj : next j = next last := h.trans (hi.trans hlast.symm)
          have hj' : j = last := by
            exact add_right_cancel (show j + 1 = last + 1 from hj)
          exact hne (Prod.ext hi hj')
      exact hskew i j hij.ne hf hb
  have htotal : ∑ i, ∑ j, K i j = 0 := by simp [K, sum_columnDiff]
  have hp := sum_over_upper_triangle K hdiag
  rw [htotal] at hp
  have hsingle :
      (∑ i, ∑ j, if i < j then K i j + K j i else 0) = K 0 last + K last 0 := by
    rw [Finset.sum_eq_single (0 : Fin n)]
    · rw [Finset.sum_eq_single last]
      · simp [hlastPos]
      · intro j _ hj
        split
        · next h => exact hpairs 0 j h (fun he => hj (congrArg Prod.snd he))
        · rfl
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      split
      · next h => exact hpairs i j h (fun he => hi (congrArg Prod.fst he))
      · rfl
    · simp
  rw [hsingle, add_comm] at hp
  have hm := hmeet last true
  rw [hlast, ite_eq_left rfl] at hm
  simp only [Bool.not_true] at hm
  change 0 = columnDiff (F last true) 0 + columnDiff (F 0 true) last at hp
  have hlastZero : F last true 0 = 0 := by simpa only [hlast] using (hzero last true).2
  simp only [columnDiff, hlast, hlastZero, (hzero 0 true).1, sub_zero,
    zero_sub, hm] at hp
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hp.symm)).symm

private theorem next_val_of_lt (i : Fin n) (hi : i.val + 1 < n) :
    (next i).val = i.val + 1 := by
  rcases next_index i with h | ⟨_, h⟩
  · exact h
  · omega

omit [AddCommGroup A] in
private theorem difference_on_complement (hn : 3 ≤ n) (D : Fin n → A) (i j : Fin n)
    (hstep : ∀ k, k ≠ i → k ≠ next i → next k ≠ i → D (next k) = D k)
    (hji : j ≠ i) (hjs : j ≠ next i) :
    D j = D (next (next i)) := by
  have hone : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have htwo : next (1 : Fin n) = ⟨2, by omega⟩ := by
    apply Fin.ext
    change (next (1 : Fin n)).val = 2
    rw [next_val_of_lt 1 (by omega), hone]
  have hbase : i + (⟨2, by omega⟩ : Fin n) = next (next i) := by
    rw [← htwo]
    simp only [next, add_assoc]
  have hpath (m : ℕ) (hm : m < n) (hm₂ : 2 ≤ m) :
      D (i + (⟨m, hm⟩ : Fin n)) = D (next (next i)) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : m = 1
      · subst m
        rw [hbase]
      · let k : Fin n := ⟨m, by omega⟩
        have hk : next k = ⟨m + 1, hm⟩ := Fin.ext (next_val_of_lt k hm)
        have hs : next (i + k) = i + next k := by simp only [next, add_assoc]
        have hz (a : Fin n) (ha : 0 < a.val) : i + a ≠ i := by
          intro e
          have e' : a = 0 := add_left_cancel (e.trans (add_zero i).symm)
          simp [e'] at ha
        have hk₀ : i + k ≠ i := hz k (by change 0 < m; omega)
        have hk₁ : i + k ≠ next i := by
          intro e
          have e' : k = 1 := add_left_cancel (show i + k = i + 1 from e)
          have := congrArg Fin.val e'
          change m = (1 : Fin n).val at this
          omega
        have hk₂ : next (i + k) ≠ i := by
          rw [hs, hk]
          exact hz _ (by simp)
        rw [← hk, ← hs, hstep _ hk₀ hk₁ hk₂]
        exact ih (by omega) (by omega)
  let k := j - i
  have hshift : i + k = j := by simp [k]
  have hk₀ : k ≠ 0 := by
    intro e
    exact hji (by simpa [e] using hshift.symm)
  have hk₁ : k ≠ 1 := by
    intro e
    exact hjs (by simpa [e, next] using hshift.symm)
  have hzero : k.val ≠ 0 := fun e => hk₀ (Fin.ext (by simpa using e))
  have hnotOne : k.val ≠ 1 := fun e => hk₁ (Fin.ext (e.trans hone.symm))
  rw [← hshift]
  exact hpath k.val k.isLt (by omega)

/-- In the odd diagonal-monodromy case, the endpoint, skew, and meeting
identities force the normalized diagonal evaluations to be independent of
the physical starting row, with coefficients in any additive commutative
group. Here `F i b j` is the evaluation of the forward diagonal starting at
`(i,b)` with a third vertex in column `j`. -/
theorem diagonal_evaluation_row_independent (hn : 5 ≤ n) (twisted : Bool)
    (hOdd : ¬ Allowed n twisted) (F : Fin n → Bool → Fin n → A)
    (hzero : ∀ i b, F i b i = 0 ∧ F i b (next i) = 0)
    (hskew : ∀ i j, i ≠ j → next i ≠ j → next j ≠ i → ∀ b c,
      (F i b (next j) - F i b j) + (F j c (next i) - F j c i) = 0)
    (hmeet : ∀ i b c, ¬ (rowGraph n twisted (by omega)).Adj (i, b) (next i, c) →
      F i b (next (next i)) = F (next i) c i) :
    ∀ i j, F i true j = F i false j := by
  let G (i : Fin n) (b : Bool) := F i (diagonalRow i b)
  have gzero (i : Fin n) (b : Bool) : G i b i = 0 ∧ G i b (next i) = 0 :=
    hzero i (diagonalRow i b)
  have gskew (i j : Fin n) (hij : i ≠ j) (hij' : next i ≠ j) (hji' : next j ≠ i)
      (b c : Bool) : columnDiff (G i b) j + columnDiff (G j c) i = 0 :=
    hskew i j hij hij' hji' (diagonalRow i b) (diagonalRow j c)
  have gmeet (i : Fin n) (b : Bool) :
      G i b (next (next i)) = G (next i) (if next i = 0 then !b else b) i :=
    hmeet i _ _ (diagonal_nonadj (by omega) twisted hOdd i b)
  let D (i j : Fin n) := G i true j - G i false j
  let x (i : Fin n) := D i (next (next i))
  have hconst (i j : Fin n) (hji : j ≠ i) (hjs : j ≠ next i) : D i j = x i := by
    apply difference_on_complement (by omega) (D i) i j _ hji hjs
    intro k hki hks hsk
    have he : columnDiff (G i true) k = columnDiff (G i false) k :=
      add_right_cancel ((gskew i k hki.symm hks.symm hsk true true).trans
        (gskew i k hki.symm hks.symm hsk false true).symm)
    simp only [D, sub_eq_sub_iff_add_eq_add]
    simpa only [columnDiff, sub_eq_sub_iff_add_eq_add, add_comm] using he
  have xstep (i : Fin n) (hi : next i ≠ 0) : x i = x (next i) := by
    have htrue := gmeet i true
    have hfalse := gmeet i false
    simp only [ite_eq_right hi] at htrue hfalse
    have hprev : D (next i) i = x (next i) :=
      hconst (next i) i (next_ne (by omega) i).symm (next_next_ne (by omega) i).symm
    simpa only [x, D, htrue, hfalse] using
      (show D (next i) i = x (next i) from hprev)
  have hx0 : x 0 = 0 := by
    have hseam : D 0 (prev 0) = 0 :=
      sub_eq_zero.mpr (seam_difference_zero (by omega) G gzero
        (fun i j hij h₁ h₂ => gskew i j hij h₁ h₂ true true) gmeet)
    have hne : (prev (0 : Fin n)) ≠ 0 := prev_ne (by omega) 0
    have hne' : prev (0 : Fin n) ≠ next 0 := prev_ne_next (by omega) 0
    exact (hconst 0 (prev 0) hne hne').symm.trans hseam
  have hx (i : Fin n) : x i = 0 := by
    suffices h : ∀ (m : ℕ) (hm : m < n), x ⟨m, hm⟩ = 0 from h i.val i.isLt
    intro m
    induction m with
    | zero =>
      intro hm
      have h : (⟨0, hm⟩ : Fin n) = 0 := Fin.ext (by simp)
      rwa [h]
    | succ m ih =>
      intro hm
      let k : Fin n := ⟨m, by omega⟩
      have he : next k = ⟨m + 1, hm⟩ := Fin.ext (next_val_of_lt k hm)
      have hnz : next k ≠ 0 := by
        rw [he]
        intro h
        have := congrArg Fin.val h
        simp at this
      rw [← he, ← xstep k hnz]
      exact ih (by omega)
  intro i j
  have hD : D i j = 0 := by
    by_cases hji : j = i
    · simp [hji, D, (gzero i true).1, (gzero i false).1]
    by_cases hjs : j = next i
    · simp [hjs, D, (gzero i true).2, (gzero i false).2]
    exact (hconst i j hji hjs).trans (hx i)
  have hG : G i true j = G i false j := sub_eq_zero.mp hD
  by_cases h : i.val % 2 = 0
  · simpa [G, diagonalRow, h] using hG
  · simpa [G, diagonalRow, h] using hG.symm

end BipartiteLadder
