/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap
   mirror-E: none(waiver:adjacent-interval-swap-classification)
   anchors: [mathlib/module/Mathlib.Order.Fin.Basic]
   utility: none
   digest: Adjacent interval swaps classify the nonidentity overlap and its successor cutoffs. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherAvoiderClassification
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-! The overlap of the two increasing decompositions in the circular 1432 count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArcherCircular1432

/-- The adjacent, nonempty value intervals `[first, middle)` and `[middle, last)` are
exchanged, with all values within each interval still in increasing order. -/
@[ext] structure AdjacentIntervalSwapCuts (n : ℕ) where
  first : ℕ
  middle : ℕ
  last : ℕ
  first_lt_middle : first < middle
  middle_lt_last : middle < last
  last_le_size : last ≤ n

namespace AdjacentIntervalSwapCuts

variable {n : ℕ}

private def exchange (a p c i : ℕ) : ℕ :=
  if i < a then i else if i < p then i + (c - p) else if i < c then a + (i - p) else i

private theorem exchange_lt {a p c i : ℕ} (hap : a < p) (hc : c ≤ n) (hi : i < n) :
    exchange a p c i < n := by
  unfold exchange
  split_ifs <;> omega

private theorem exchange_inverse {a p c : ℕ} (hap : a < p) (hpc : p < c) (i : ℕ) :
    exchange a (a + (c - p)) c (exchange a p c i) = i := by
  by_cases ha : i < a
  · simp [exchange, ha]
  by_cases hp : i < p
  · rw [show exchange a p c i = i + (c - p) by simp [exchange, ha, hp]]
    simp only [exchange, if_neg (show ¬ i + (c - p) < a by omega),
      if_neg (show ¬ i + (c - p) < a + (c - p) by omega),
      if_pos (show i + (c - p) < c by omega)]
    omega
  by_cases hc : i < c
  · rw [show exchange a p c i = a + (i - p) by simp [exchange, ha, hp, hc]]
    simp only [exchange, if_neg (show ¬ a + (i - p) < a by omega),
      if_pos (show a + (i - p) < a + (c - p) by omega)]
    omega
  · have hn : ¬ i < a + (c - p) := by omega
    simp [exchange, ha, hp, hc, hn]

/-- The position at which the two exchanged intervals meet in the resulting word. -/
def positionCut (t : AdjacentIntervalSwapCuts n) : ℕ :=
  t.first + (t.last - t.middle)

private theorem first_lt_positionCut (t : AdjacentIntervalSwapCuts n) :
    t.first < t.positionCut := by
  have := t.middle_lt_last
  unfold positionCut
  omega

private theorem positionCut_lt_last (t : AdjacentIntervalSwapCuts n) :
    t.positionCut < t.last := by
  have := t.first_lt_middle
  have := t.middle_lt_last
  unfold positionCut
  omega

private theorem complementary_cut (t : AdjacentIntervalSwapCuts n) :
    t.first + (t.last - t.positionCut) = t.middle := by
  have := t.first_lt_middle
  have := t.middle_lt_last
  unfold positionCut
  omega

/-- Read the exchanged intervals from left to right as a permutation of the labels. -/
def word (t : AdjacentIntervalSwapCuts n) : Equiv.Perm (Fin n) where
  toFun i := ⟨exchange t.first t.positionCut t.last i.val,
    exchange_lt t.first_lt_positionCut t.last_le_size i.isLt⟩
  invFun i := ⟨exchange t.first t.middle t.last i.val,
    exchange_lt t.first_lt_middle t.last_le_size i.isLt⟩
  left_inv i := by
    apply Fin.ext
    have hi := exchange_inverse t.first_lt_positionCut t.positionCut_lt_last i.val
    rw [t.complementary_cut] at hi
    exact hi
  right_inv i := by
    apply Fin.ext
    exact exchange_inverse t.first_lt_middle t.middle_lt_last i.val

/-- An inversion consists of one position in each exchanged interval, in that order. -/
theorem word_inversion_iff (t : AdjacentIntervalSwapCuts n) (i j : Fin n) :
    WordInversion t.word i j ↔
      t.first ≤ i.val ∧ i.val < t.positionCut ∧ t.positionCut ≤ j.val ∧ j.val < t.last := by
  have := t.first_lt_positionCut
  have := t.positionCut_lt_last
  change (i.val < j.val ∧ exchange t.first t.positionCut t.last j.val <
    exchange t.first t.positionCut t.last i.val) ↔ _
  unfold exchange
  split_ifs <;> omega

private theorem word_ne_refl (t : AdjacentIntervalSwapCuts n) :
    t.word ≠ Equiv.refl (Fin n) := by
  have ha := t.first_lt_positionCut
  have hp := t.positionCut_lt_last
  have hc := t.last_le_size
  let i : Fin n := ⟨t.first, by omega⟩
  let j : Fin n := ⟨t.positionCut, by omega⟩
  have h := (t.word_inversion_iff i j).mpr ⟨le_rfl, ha, le_rfl, hp⟩
  intro he
  rw [he] at h
  exact h.1.not_gt h.2

private theorem word_blocks_and_shuffle (t : AdjacentIntervalSwapCuts n) :
    TwoIncreasingPositionBlocks t.word ∧ ShufflesIncreasingValueIntervals t.word := by
  have ha := t.first_lt_positionCut
  have hp := t.positionCut_lt_last
  have hc := t.last_le_size
  constructor
  · apply (twoIncreasingPositionBlocks_iff_inversion_cut t.word.injective).mpr
    refine ⟨t.positionCut, by omega, fun i j h => ?_⟩
    have h' := (t.word_inversion_iff i j).mp h
    exact ⟨h'.2.1, h'.2.2.1⟩
  · apply (shufflesIncreasingValueIntervals_iff_inversion_cut t.word.injective).mpr
    refine ⟨t.middle, t.middle_lt_last.le.trans hc, fun i j h => ?_⟩
    obtain ⟨hi, hip, hjp, hj⟩ := (t.word_inversion_iff i j).mp h
    change exchange t.first t.positionCut t.last j.val < t.middle ∧
      t.middle ≤ exchange t.first t.positionCut t.last i.val
    have hja : ¬ j.val < t.first := by omega
    simp only [exchange, if_neg hi.not_gt, if_pos hip, if_neg hja, if_neg hjp.not_gt, if_pos hj]
    have := t.complementary_cut
    omega

private theorem cuts_le_of_word_eq {s t : AdjacentIntervalSwapCuts n} (h : s.word = t.word) :
    t.first ≤ s.first ∧ t.positionCut ≤ s.positionCut ∧ s.last ≤ t.last := by
  have ha := s.first_lt_positionCut
  have hp := s.positionCut_lt_last
  have hc := s.last_le_size
  let i : Fin n := ⟨s.first, by omega⟩
  let j : Fin n := ⟨s.positionCut, by omega⟩
  let k : Fin n := ⟨s.last - 1, by omega⟩
  have hij := (s.word_inversion_iff i j).mpr ⟨le_rfl, ha, le_rfl, hp⟩
  have hpk : s.positionCut ≤ k.val := by
    change s.positionCut ≤ s.last - 1
    omega
  have hkl : k.val < s.last := by
    change s.last - 1 < s.last
    omega
  have hik := (s.word_inversion_iff i k).mpr ⟨le_rfl, ha, hpk, hkl⟩
  rw [h] at hij hik
  have hj' := (t.word_inversion_iff i j).mp hij
  have hk' : s.last - 1 < t.last := ((t.word_inversion_iff i k).mp hik).2.2.2
  exact ⟨hj'.1, hj'.2.2.1, by omega⟩

private theorem word_injective : Function.Injective (word (n := n)) := by
  intro s t h
  obtain ⟨ha, hp, hc⟩ := cuts_le_of_word_eq h
  obtain ⟨ha', hp', hc'⟩ := cuts_le_of_word_eq h.symm
  have first_eq := ha'.antisymm ha
  have pos_eq := hp'.antisymm hp
  have last_eq := hc.antisymm hc'
  refine AdjacentIntervalSwapCuts.ext first_eq ?_ last_eq
  rw [← s.complementary_cut, ← t.complementary_cut, first_eq, pos_eq, last_eq]

/-- The swap fixes the minimum exactly when its first cut is positive. -/
theorem word_zero_iff [NeZero n] (t : AdjacentIntervalSwapCuts n) :
    t.word 0 = 0 ↔ 0 < t.first := by
  have hap := t.first_lt_positionCut
  have hpc := t.positionCut_lt_last
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change exchange t.first t.positionCut t.last (0 : Fin n).val = (0 : Fin n).val at hv
    simp only [Fin.val_zero] at hv
    unfold exchange at hv
    split_ifs at hv <;> omega
  · intro h
    apply Fin.ext
    change exchange t.first t.positionCut t.last (0 : Fin n).val = (0 : Fin n).val
    simp only [Fin.val_zero]
    unfold exchange
    split_ifs <;> omega

private theorem rotate_val (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hlast : i = Fin.last m ↔ i.val + 1 = m + 1 := by
      rw [← Fin.val_inj, Fin.val_last]
      omega
    simp only [coe_finRotate, hlast]

private def nextLabel (t : AdjacentIntervalSwapCuts n) (x : ℕ) : ℕ :=
  if x + 1 = t.first then t.middle
  else if x + 1 = t.middle then if t.last < n then t.last else 0
  else if x + 1 = t.last then t.first
  else if x + 1 = n then 0
  else x + 1

private theorem successor_word_val [NeZero n] (t : AdjacentIntervalSwapCuts n)
    (hroot : t.word 0 = 0) (x : Fin n) :
    (successorOfWord t.word x).val = t.nextLabel x.val := by
  have ha := t.word_zero_iff.mp hroot
  obtain ⟨i, rfl⟩ := t.word.surjective x
  rw [show successorOfWord t.word (t.word i) = t.word (finRotate n i) by
    simp only [successorOfWord, Equiv.permCongr_apply, Equiv.symm_apply_apply]]
  change exchange t.first t.positionCut t.last (finRotate n i).val =
    t.nextLabel (exchange t.first t.positionCut t.last i.val)
  rw [rotate_val]
  have hab := t.first_lt_middle
  have hbc := t.middle_lt_last
  have hcn := t.last_le_size
  have hap := t.first_lt_positionCut
  have hpc := t.positionCut_lt_last
  have hmiddle := t.complementary_cut
  have hi := i.isLt
  have before_swap (j : ℕ) (hj : j < t.first) :
      exchange t.first t.positionCut t.last j = j := by
    simp only [exchange, if_pos hj]
  have upper (j : ℕ) (hj : t.first ≤ j) (hjp : j < t.positionCut) :
      exchange t.first t.positionCut t.last j = j + (t.last - t.positionCut) := by
    simp only [exchange, if_neg hj.not_gt, if_pos hjp]
  have lower (j : ℕ) (hjp : t.positionCut ≤ j) (hj : j < t.last) :
      exchange t.first t.positionCut t.last j = t.first + (j - t.positionCut) := by
    simp only [exchange, if_neg (show ¬ j < t.first by omega), if_neg hjp.not_gt, if_pos hj]
  have after_swap (j : ℕ) (hj : t.last ≤ j) :
      exchange t.first t.positionCut t.last j = j := by
    simp only [exchange, if_neg (show ¬ j < t.first by omega),
      if_neg (show ¬ j < t.positionCut by omega), if_neg hj.not_gt]
  by_cases hfirst : i.val < t.first
  · rw [before_swap i.val hfirst, if_neg (show i.val + 1 ≠ n by omega)]
    by_cases he : i.val + 1 = t.first
    · rw [upper (i.val + 1) (by omega) (by omega)]
      simp only [nextLabel, if_pos he]
      omega
    · rw [before_swap (i.val + 1) (by omega)]
      unfold nextLabel
      split_ifs <;> omega
  by_cases hupper : i.val < t.positionCut
  · rw [upper i.val (by omega) hupper, if_neg (show i.val + 1 ≠ n by omega)]
    by_cases he : i.val + 1 = t.positionCut
    · rw [lower (i.val + 1) (by omega) (by omega)]
      unfold nextLabel
      split_ifs <;> omega
    · rw [upper (i.val + 1) (by omega) (by omega)]
      unfold nextLabel
      split_ifs <;> omega
  by_cases hlower : i.val < t.last
  · rw [lower i.val (by omega) hlower]
    by_cases he : i.val + 1 = t.last
    · have hnext : t.first + (i.val - t.positionCut) + 1 = t.middle := by omega
      simp only [nextLabel, if_neg (show t.first + (i.val - t.positionCut) + 1 ≠ t.first by omega),
        if_pos hnext]
      by_cases htail : t.last < n
      · rw [if_neg (show i.val + 1 ≠ n by omega), after_swap (i.val + 1) (by omega), if_pos htail]
        exact he
      · rw [if_pos (show i.val + 1 = n by omega), before_swap 0 ha, if_neg htail]
    · rw [if_neg (show i.val + 1 ≠ n by omega), lower (i.val + 1) (by omega) (by omega)]
      unfold nextLabel
      split_ifs <;> omega
  rw [after_swap i.val (by omega)]
  by_cases hwrap : i.val + 1 = n
  · rw [if_pos hwrap, before_swap 0 ha]
    unfold nextLabel
    split_ifs <;> omega
  · rw [if_neg hwrap, after_swap (i.val + 1) (by omega)]
    unfold nextLabel
    split_ifs <;> omega

private theorem avoidsDecreasing_of_labels {k m : ℕ}
    (π : Equiv.Perm (Fin n)) (hkm : m < k) (label : Fin n → Fin m)
    (increasing : ∀ ⦃i j⦄, i < j → label i = label j → π i ≤ π j) :
    AvoidsDecreasing π k := by
  rintro ⟨i, hi, hd⟩
  have distinct {a b : Fin k} (hab : a < b) (he : label (i a) = label (i b)) : False :=
    (hd hab).not_ge (increasing (hi hab) he)
  have hinj : Function.Injective (fun j => label (i j)) := by
    intro a b he
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (distinct hab he).elim
    · exact hab
    · exact (distinct hab he.symm).elim
  have hcard : k ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  exact hkm.not_ge hcard

private theorem contains_decreasing_three (π : Equiv.Perm (Fin n)) (a b c : Fin n)
    (hab : a.val < b.val) (hbc : b.val < c.val)
    (hba : (π b).val < (π a).val) (hcb : (π c).val < (π b).val) :
    ¬ AvoidsDecreasing π 3 := by
  intro h
  let i : Fin 3 → Fin n := ![a, b, c]
  apply h
  refine ⟨i, Fin.strictMono_iff_lt_succ.mpr ?_, Fin.strictAnti_iff_succ_lt.mpr ?_⟩
  · intro j
    fin_cases j
    · exact Fin.lt_def.mpr hab
    · exact Fin.lt_def.mpr hbc
  · intro j
    fin_cases j
    · exact Fin.lt_def.mpr hba
    · exact Fin.lt_def.mpr hcb

private theorem contains_decreasing_four (π : Equiv.Perm (Fin n))
    (a b c d : Fin n) (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val)
    (hba : (π b).val < (π a).val) (hcb : (π c).val < (π b).val)
    (hdc : (π d).val < (π c).val) : ¬ AvoidsDecreasing π 4 := by
  intro h
  let i : Fin 4 → Fin n := ![a, b, c, d]
  apply h
  refine ⟨i, Fin.strictMono_iff_lt_succ.mpr ?_, Fin.strictAnti_iff_succ_lt.mpr ?_⟩
  · intro j
    fin_cases j
    · exact Fin.lt_def.mpr hab
    · exact Fin.lt_def.mpr hbc
    · exact Fin.lt_def.mpr hcd
  · intro j
    fin_cases j
    · exact Fin.lt_def.mpr hba
    · exact Fin.lt_def.mpr hcb
    · exact Fin.lt_def.mpr hdc

private theorem next_first (t : AdjacentIntervalSwapCuts n) (ha : 0 < t.first) :
    nextLabel t (t.first - 1) = t.middle := by
  unfold nextLabel
  split_ifs <;> omega

private theorem next_middle (t : AdjacentIntervalSwapCuts n) :
    nextLabel t (t.middle - 1) = if t.last < n then t.last else 0 := by
  have := t.first_lt_middle
  unfold nextLabel
  split_ifs <;> omega

private theorem next_last (t : AdjacentIntervalSwapCuts n) :
    nextLabel t (t.last - 1) = t.first := by
  have := t.first_lt_middle
  have := t.middle_lt_last
  unfold nextLabel
  split_ifs <;> omega

private theorem next_wrap (t : AdjacentIntervalSwapCuts n) (htail : t.last < n) :
    nextLabel t (n - 1) = 0 := by
  have := t.first_lt_middle
  have := t.middle_lt_last
  unfold nextLabel
  split_ifs <;> omega

private theorem next_regular (t : AdjacentIntervalSwapCuts n) {x : ℕ}
    (hx : x + 1 < n) (hfirst : x + 1 ≠ t.first) (hmiddle : x + 1 ≠ t.middle)
    (hlast : x + 1 ≠ t.last) : nextLabel t x = x + 1 := by
  simp only [nextLabel, if_neg hfirst, if_neg hmiddle, if_neg hlast, if_neg hx.ne]

/-- The successor of a minimum-rooted swap avoids a decreasing triple exactly when
the swapped intervals reach the end and the lower interval has length one. -/
theorem avoidsDecreasing_three_iff [NeZero n] (t : AdjacentIntervalSwapCuts n)
    (hroot : t.word 0 = 0) :
    AvoidsDecreasing (successorOfWord t.word) 3 ↔
      t.last = n ∧ t.middle = t.first + 1 := by
  have ha := t.word_zero_iff.mp hroot
  have hab := t.first_lt_middle
  have hbc := t.middle_lt_last
  have hc := t.last_le_size
  constructor
  · intro h
    by_cases htail : t.last < n
    · let a : Fin n := ⟨t.first - 1, by omega⟩
      let c : Fin n := ⟨t.last - 1, by omega⟩
      let d : Fin n := ⟨n - 1, by omega⟩
      apply False.elim
      refine contains_decreasing_three (successorOfWord t.word) a c d ?_ ?_ ?_ ?_ h
      · change t.first - 1 < t.last - 1
        omega
      · change t.last - 1 < n - 1
        omega
      · rw [t.successor_word_val hroot c, t.successor_word_val hroot a]
        change t.nextLabel (t.last - 1) < t.nextLabel (t.first - 1)
        rw [t.next_last, t.next_first ha]
        exact hab
      · rw [t.successor_word_val hroot d, t.successor_word_val hroot c]
        change t.nextLabel (n - 1) < t.nextLabel (t.last - 1)
        rw [t.next_wrap htail, t.next_last]
        exact ha
    refine ⟨by omega, ?_⟩
    by_contra hlength
    let a : Fin n := ⟨t.first - 1, by omega⟩
    let b : Fin n := ⟨t.first, by omega⟩
    let c : Fin n := ⟨t.last - 1, by omega⟩
    have hb := t.next_regular (x := t.first) (by omega) (by omega) (by omega) (by omega)
    refine contains_decreasing_three (successorOfWord t.word) a b c ?_ ?_ ?_ ?_ h
    · change t.first - 1 < t.first
      omega
    · change t.first < t.last - 1
      omega
    · rw [t.successor_word_val hroot b, t.successor_word_val hroot a]
      change t.nextLabel t.first < t.nextLabel (t.first - 1)
      rw [hb, t.next_first ha]
      omega
    · rw [t.successor_word_val hroot c, t.successor_word_val hroot b]
      change t.nextLabel (t.last - 1) < t.nextLabel t.first
      rw [t.next_last, hb]
      omega
  · rintro ⟨htail, hlength⟩
    let label (i : Fin n) : Fin 2 :=
      ⟨if i.val + 1 = t.middle ∨ i.val + 1 = t.last then 1 else 0, by split_ifs <;> decide⟩
    apply avoidsDecreasing_of_labels (successorOfWord t.word) (by decide : 2 < 3) label
    intro i j hij he
    have hij' := Fin.lt_def.mp hij
    have hi := i.isLt
    have hj := j.isLt
    have hlabels := congrArg Fin.val he
    dsimp only [label] at hlabels
    rw [Fin.le_def, t.successor_word_val hroot i, t.successor_word_val hroot j]
    unfold nextLabel
    simp only [if_neg (show ¬ t.last < n by omega)]
    split_ifs at hlabels <;> try omega
    all_goals split_ifs <;> omega

/-- The successor of a minimum-rooted swap avoids a decreasing quadruple exactly when
the swapped intervals reach the end or both have length one. -/
theorem avoidsDecreasing_four_iff [NeZero n] (t : AdjacentIntervalSwapCuts n)
    (hroot : t.word 0 = 0) :
    AvoidsDecreasing (successorOfWord t.word) 4 ↔
      t.last = n ∨ (t.middle = t.first + 1 ∧ t.last = t.middle + 1) := by
  have ha := t.word_zero_iff.mp hroot
  have hab := t.first_lt_middle
  have hbc := t.middle_lt_last
  have hc := t.last_le_size
  constructor
  · intro h
    by_cases ht : t.last = n
    · exact Or.inl ht
    have htail : t.last < n := by omega
    have witness (s : ℕ) (hs : 0 < s) (hs' : s + 1 < t.last)
        (hregular : t.nextLabel s = s + 1) (hdrop : s + 1 < t.nextLabel (s - 1))
        (hsc : t.first < s + 1) : False := by
      let a : Fin n := ⟨s - 1, by omega⟩
      let b : Fin n := ⟨s, by omega⟩
      let c : Fin n := ⟨t.last - 1, by omega⟩
      let d : Fin n := ⟨n - 1, by omega⟩
      refine contains_decreasing_four (successorOfWord t.word) a b c d ?_ ?_ ?_ ?_ ?_ ?_ h
      · change s - 1 < s
        omega
      · change s < t.last - 1
        omega
      · change t.last - 1 < n - 1
        omega
      · rw [t.successor_word_val hroot b, t.successor_word_val hroot a]
        change t.nextLabel s < t.nextLabel (s - 1)
        rwa [hregular]
      · rw [t.successor_word_val hroot c, t.successor_word_val hroot b]
        change t.nextLabel (t.last - 1) < t.nextLabel s
        rwa [t.next_last, hregular]
      · rw [t.successor_word_val hroot d, t.successor_word_val hroot c]
        change t.nextLabel (n - 1) < t.nextLabel (t.last - 1)
        rwa [t.next_wrap htail, t.next_last]
    refine Or.inr ⟨?_, ?_⟩
    · by_contra hlength
      have hregular := t.next_regular (x := t.first) (by omega) (by omega) (by omega) (by omega)
      refine witness t.first ha (by omega) hregular ?_ (by omega)
      rw [t.next_first ha]
      omega
    · by_contra hlength
      have hregular := t.next_regular (x := t.middle) (by omega) (by omega) (by omega) (by omega)
      refine witness t.middle (by omega) (by omega) hregular ?_ (by omega)
      rw [t.next_middle, if_pos htail]
      omega
  · intro hshape
    by_cases htail : t.last = n
    · let label (i : Fin n) : Fin 3 :=
        ⟨if i.val + 1 = t.first then 1
          else if i.val + 1 = t.middle ∨ i.val + 1 = n then 2 else 0,
          by split_ifs <;> decide⟩
      apply avoidsDecreasing_of_labels (successorOfWord t.word) (by decide : 3 < 4) label
      intro i j hij he
      have hij' := Fin.lt_def.mp hij
      have hi := i.isLt
      have hj := j.isLt
      have hlabels := congrArg Fin.val he
      dsimp only [label] at hlabels
      rw [Fin.le_def, t.successor_word_val hroot i, t.successor_word_val hroot j]
      unfold nextLabel
      simp only [if_neg (show ¬ t.last < n by omega)]
      split_ifs at hlabels <;> try omega
      all_goals split_ifs <;> omega
    · obtain ⟨hlower, hupper⟩ := hshape.resolve_left htail
      let label (i : Fin n) : Fin 3 :=
        ⟨if i.val + 1 = t.last then 1
          else if i.val + 1 = n then 2 else 0,
          by split_ifs <;> decide⟩
      apply avoidsDecreasing_of_labels (successorOfWord t.word) (by decide : 3 < 4) label
      intro i j hij he
      have hij' := Fin.lt_def.mp hij
      have hi := i.isLt
      have hj := j.isLt
      have hlabels := congrArg Fin.val he
      dsimp only [label] at hlabels
      rw [Fin.le_def, t.successor_word_val hroot i, t.successor_word_val hroot j]
      unfold nextLabel
      simp only [if_pos (show t.last < n by omega)]
      split_ifs at hlabels <;> try omega
      all_goals split_ifs <;> omega

end AdjacentIntervalSwapCuts

private theorem eq_of_same_inversions {n : ℕ} {w v : Equiv.Perm (Fin n)}
    (h : ∀ i j, WordInversion w i j ↔ WordInversion v i j) : w = v := by
  have inc : StrictMono (fun x => v (w.symm x)) := by
    intro x y hxy
    have hval : w (w.symm x) < w (w.symm y) := by
      simpa only [Equiv.apply_symm_apply] using hxy
    rcases lt_trichotomy (w.symm x) (w.symm y) with hpos | he | hpos
    · refine lt_of_le_of_ne (le_of_not_gt ?_) (fun hv => hpos.ne (v.injective hv))
      intro hv
      exact hval.not_gt ((h _ _).mpr ⟨hpos, hv⟩).2
    · exact (hval.ne (congrArg (fun i => w i) he)).elim
    · exact ((h _ _).mp ⟨hpos, hval⟩).2
  apply Equiv.ext
  intro i
  have hi := inc.apply_eq (x := w i)
  simpa only [Equiv.symm_apply_apply] using hi.symm

private theorem exists_swap_cuts_of_overlap {n : ℕ} {w : Equiv.Perm (Fin n)}
    (hne : w ≠ Equiv.refl (Fin n)) (hpos : TwoIncreasingPositionBlocks w)
    (hval : ShufflesIncreasingValueIntervals w) :
    ∃ t : AdjacentIntervalSwapCuts n, t.word = w := by
  classical
  obtain ⟨p, _, hpos⟩ := (twoIncreasingPositionBlocks_iff_inversion_cut w.injective).mp hpos
  obtain ⟨q, _, hval⟩ := (shufflesIncreasingValueIntervals_iff_inversion_cut w.injective).mp hval
  have hinv : ∃ i j, WordInversion w i j := by
    by_contra h
    have inc : StrictMono (w : Fin n → Fin n) := by
      intro i j hij
      exact lt_of_le_of_ne (le_of_not_gt fun hv => h ⟨i, j, hij, hv⟩)
        (fun he => hij.ne (w.injective he))
    exact hne (Equiv.ext fun i => inc.apply_eq (x := i))
  let upper := Finset.univ.filter (fun i : Fin n => i.val < p ∧ q ≤ (w i).val)
  let lower := Finset.univ.filter (fun j : Fin n => p ≤ j.val ∧ (w j).val < q)
  have mem_upper {i : Fin n} : i ∈ upper ↔ i.val < p ∧ q ≤ (w i).val := by simp [upper]
  have mem_lower {j : Fin n} : j ∈ lower ↔ p ≤ j.val ∧ (w j).val < q := by simp [lower]
  have inv_iff (i j : Fin n) : WordInversion w i j ↔ i ∈ upper ∧ j ∈ lower := by
    rw [mem_upper, mem_lower]
    constructor
    · intro h
      exact ⟨⟨(hpos h).1, (hval h).2⟩, ⟨(hpos h).2, (hval h).1⟩⟩
    · rintro ⟨⟨hi, hwi⟩, ⟨hj, hwj⟩⟩
      exact ⟨Fin.lt_def.mpr (hi.trans_le hj), Fin.lt_def.mpr (hwj.trans_le hwi)⟩
  obtain ⟨i, j, hij⟩ := hinv
  have hupper : upper.Nonempty := ⟨i, ((inv_iff i j).mp hij).1⟩
  have hlower : lower.Nonempty := ⟨j, ((inv_iff i j).mp hij).2⟩
  let a := upper.min' hupper
  let z := lower.max' hlower
  have ha : a ∈ upper := Finset.min'_mem _ _
  have hz : z ∈ lower := Finset.max'_mem _ _
  have hap := (mem_upper.mp ha).1
  have hpz := (mem_lower.mp hz).1
  -- The left block is increasing, so its high values occupy its final positions.
  have upper_iff (x : Fin n) : x ∈ upper ↔ a.val ≤ x.val ∧ x.val < p := by
    constructor
    · intro hx
      exact ⟨Fin.le_def.mp (Finset.min'_le upper x hx), (mem_upper.mp hx).1⟩
    · rintro ⟨hax, hxp⟩
      apply mem_upper.mpr
      refine ⟨hxp, (mem_upper.mp ha).2.trans ?_⟩
      apply le_of_not_gt
      intro hwxa
      have hne : a ≠ x := by
        intro he
        exact hwxa.ne (congrArg (fun i : Fin n => (w i).val) he.symm)
      have hax' : a < x := lt_of_le_of_ne (Fin.le_def.mpr hax) hne
      exact hxp.not_ge
        (hpos (show WordInversion w a x from ⟨hax', Fin.lt_def.mpr hwxa⟩)).2
  -- The right block is increasing, so its low values occupy its initial positions.
  have lower_iff (x : Fin n) : x ∈ lower ↔ p ≤ x.val ∧ x.val ≤ z.val := by
    constructor
    · intro hx
      exact ⟨(mem_lower.mp hx).1, Fin.le_def.mp (Finset.le_max' lower x hx)⟩
    · rintro ⟨hpx, hxz⟩
      apply mem_lower.mpr
      refine ⟨hpx, ?_⟩
      have hwxz : (w x).val ≤ (w z).val := by
        apply le_of_not_gt
        intro hwzx
        have hxz' : x < z := lt_of_le_of_ne (Fin.le_def.mpr hxz)
          (fun he => hwzx.ne (congrArg (fun k => (w k).val) he.symm))
        exact (hpos (show WordInversion w x z from ⟨hxz', Fin.lt_def.mpr hwzx⟩)).1.not_ge hpx
      exact hwxz.trans_lt (mem_lower.mp hz).2
  have hzn := z.isLt
  let t : AdjacentIntervalSwapCuts n :=
    ⟨a.val, a.val + (z.val + 1 - p), z.val + 1, by omega, by omega, by omega⟩
  have ht : t.positionCut = p := by
    change a.val + (z.val + 1 - (a.val + (z.val + 1 - p))) = p
    omega
  refine ⟨t, eq_of_same_inversions ?_⟩
  intro x y
  rw [t.word_inversion_iff, inv_iff, upper_iff, lower_iff, ht]
  change (a.val ≤ x.val ∧ x.val < p ∧ p ≤ y.val ∧ y.val < z.val + 1) ↔
    (a.val ≤ x.val ∧ x.val < p) ∧ (p ≤ y.val ∧ y.val ≤ z.val)
  omega

/-- The nonidentity overlap of the two decompositions consists precisely of the words
obtained by exchanging adjacent value intervals. The three cuts are unique. -/
theorem nonidentity_overlap_iff_unique_swap {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (w ≠ Equiv.refl (Fin n) ∧ TwoIncreasingPositionBlocks w ∧
      ShufflesIncreasingValueIntervals w) ↔
      ∃! t : AdjacentIntervalSwapCuts n, t.word = w := by
  constructor
  · rintro ⟨hne, hpos, hval⟩
    obtain ⟨t, ht⟩ := exists_swap_cuts_of_overlap hne hpos hval
    exact ⟨t, ht, fun s hs => AdjacentIntervalSwapCuts.word_injective (hs.trans ht.symm)⟩
  · rintro ⟨t, rfl, _⟩
    exact ⟨t.word_ne_refl, t.word_blocks_and_shuffle⟩

end ArcherCircular1432
