/- GID: D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockIndex
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/WachsWeakOrder/BlockIndex
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Ordered block indices for positions around an odd singleton. -/

import D5.S3.Combinatorics.Permutation.WachsWeakOrder.OddRecord

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.WachsWeakOrder

variable {m : ℕ}

abbrev Block (m : ℕ) := Fin (m + 1)

/-- Index of the position block for a tiling with singleton at `r`. -/
def blockOf (r i : Pos m) : Block m :=
  ⟨if i ≤ r then i.val / 2 else (i.val + 1) / 2, by
    have hi := i.isLt
    split <;> omega⟩

/-- First position of a block in the tiling with singleton at `r`. -/
def blockHead (r : Pos m) (a : Block m) : Pos m :=
  ⟨2 * a.val - if blockOf r r < a then 1 else 0, by
    have ha := a.isLt
    split <;> omega⟩

theorem blockOf_self_val (r : Pos m) : (blockOf r r).val = r.val / 2 := by
  simp [blockOf]

theorem blockOf_mono (r : Pos m) : Monotone (blockOf r) := by
  intro i j h
  change i.val ≤ j.val at h
  change (if i ≤ r then i.val / 2 else (i.val + 1) / 2) ≤
    (if j ≤ r then j.val / 2 else (j.val + 1) / 2)
  split <;> split <;> (first | omega | rename_i hi hj; exact (hi (h.trans hj)).elim)

theorem blockOf_left_iff {r i : Pos m} (hr : r.val % 2 = 0) :
    blockOf r i < blockOf r r ↔ i < r := by
  change _ < _ ↔ i.val < r.val
  change (if i ≤ r then i.val / 2 else (i.val + 1) / 2) < (blockOf r r).val ↔ _
  rw [blockOf_self_val]
  by_cases h : i ≤ r
  · have hv : i.val ≤ r.val := h
    rw [ite_eq_left h]
    omega
  · have hv : r.val < i.val := lt_of_not_ge h
    rw [ite_eq_right h]
    omega

theorem blockOf_right_iff {r i : Pos m} (hr : r.val % 2 = 0) :
    blockOf r r < blockOf r i ↔ r < i := by
  change _ < _ ↔ r.val < i.val
  change (blockOf r r).val < (if i ≤ r then i.val / 2 else (i.val + 1) / 2) ↔ _
  rw [blockOf_self_val]
  by_cases h : i ≤ r
  · have hv : i.val ≤ r.val := h
    rw [ite_eq_left h]
    omega
  · have hv : r.val < i.val := lt_of_not_ge h
    rw [ite_eq_right h]
    omega

theorem blockOf_eq_singleton {r i : Pos m} (hr : r.val % 2 = 0) :
    blockOf r i = blockOf r r ↔ i = r := by
  refine ⟨fun h => le_antisymm ?_ ?_, fun h => h ▸ rfl⟩
  · exact le_of_not_gt fun H => (ne_of_gt ((blockOf_right_iff hr).mpr H)) h
  · exact le_of_not_gt fun H => (ne_of_lt ((blockOf_left_iff hr).mpr H)) h

theorem blockOf_blockHead {r : Pos m} (hr : r.val % 2 = 0) (a : Block m) :
    blockOf r (blockHead r a) = a := by
  apply Fin.ext
  have ha : (blockOf r r).val = r.val / 2 := blockOf_self_val r
  by_cases h : blockOf r r < a
  · have hv : (blockOf r r).val < a.val := h
    have hb : (blockHead r a).val = 2 * a.val - 1 := by simp [blockHead, h]
    have hn : ¬ blockHead r a ≤ r := by change ¬ (blockHead r a).val ≤ r.val; omega
    simp only [blockOf, hn, ↓reduceIte, hb]
    omega
  · have hv : a.val ≤ (blockOf r r).val := le_of_not_gt h
    have hb : (blockHead r a).val = 2 * a.val := by simp [blockHead, h]
    have hl : blockHead r a ≤ r := by change (blockHead r a).val ≤ r.val; omega
    simp only [blockOf, hl, ↓reduceIte, hb]
    omega

theorem lt_of_blockOf_lt {r i j : Pos m} (h : blockOf r i < blockOf r j) : i < j :=
  lt_of_not_ge fun hle => (not_lt_of_ge (blockOf_mono r hle)) h

theorem blockOf_offset {r i : Pos m} (hr : r.val % 2 = 0) :
    i.val = (blockHead r (blockOf r i)).val ∨
      i.val = (blockHead r (blockOf r i)).val + 1 := by
  by_cases h : i ≤ r
  · have hn : ¬ blockOf r r < blockOf r i := fun H =>
      (not_lt_of_ge h) ((blockOf_right_iff hr).mp H)
    simp only [blockHead, hn, ↓reduceIte, Nat.sub_zero]
    have he : (blockOf r i).val = i.val / 2 := by simp [blockOf, h]
    omega
  · have hb := (blockOf_right_iff hr).mpr (lt_of_not_ge h)
    simp only [blockHead, hb, ↓reduceIte]
    have he : (blockOf r i).val = (i.val + 1) / 2 := by simp [blockOf, h]
    have hl : r.val < i.val := lt_of_not_ge h
    omega

theorem blockOf_ordered_pair {r i j : Pos m} (hr : r.val % 2 = 0)
    (hij : i < j) (he : blockOf r i = blockOf r j) :
    i = blockHead r (blockOf r i) ∧ j.val = i.val + 1 := by
  have hi := blockOf_offset (i := i) hr
  have hj := blockOf_offset (i := j) hr
  rw [← he] at hj
  have hv : i.val < j.val := hij
  exact ⟨Fin.ext (by omega), by omega⟩

theorem pairStart_blockOf_eq {r i j : Pos m} (h : PairStart r i)
    (hj : j.val = i.val + 1) (hr : r.val % 2 = 0) :
    blockOf r i = blockOf r j := by
  apply Fin.ext
  change (if i ≤ r then i.val / 2 else (i.val + 1) / 2) =
    (if j ≤ r then j.val / 2 else (j.val + 1) / 2)
  rcases h with ⟨hi, he⟩ | ⟨hi, he⟩
  · have hv : i.val < r.val := hi
    have hjr : j ≤ r := show j.val ≤ r.val by omega
    rw [ite_eq_left hi.le, ite_eq_left hjr]
    omega
  · have hv : r.val < i.val := hi
    have hrj : r < j := show r.val < j.val by omega
    rw [ite_eq_right (not_le_of_gt hi), ite_eq_right (not_le_of_gt hrj)]
    omega

/-- Two distinct positions of a block before the cut are paired in an input
whose singleton is at or beyond the cut. -/
theorem valuePair_of_same_block_left {r i j : Pos m} {w : Perm m}
    (hw : IsWachs w) (hr : r.val % 2 = 0) (hrs : r ≤ singleton w)
    (h : blockOf r i < blockOf r r) (he : blockOf r i = blockOf r j) (hne : i ≠ j) :
    ValuePair w i j := by
  have forward {a b : Pos m} (hab : a < b) (hh : blockOf r a < blockOf r r)
      (heq : blockOf r a = blockOf r b) : ValuePair w a b := by
    rcases blockOf_ordered_pair hr hab heq with ⟨ha, hba⟩
    have heven : a.val % 2 = 0 := by
      have hhead : (blockHead r (blockOf r a)).val = 2 * (blockOf r a).val := by
        simp [blockHead, not_lt_of_gt hh]
      have hval : a.val = (blockHead r (blockOf r a)).val := congrArg Fin.val ha
      omega
    exact valuePair_of_start hw (.inl ⟨lt_of_lt_of_le ((blockOf_left_iff hr).mp hh) hrs, heven⟩) hba
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact forward hij h he
  · exact (forward hji (he ▸ h) he.symm).symm

/-- Two distinct positions of a block after the cut are paired in an upper
bound whose singleton is at or before the cut. -/
theorem valuePair_of_same_block_right {r i j : Pos m} {w : Perm m}
    (hw : IsWachs w) (hr : r.val % 2 = 0) (hsr : singleton w ≤ r)
    (h : blockOf r r < blockOf r i) (he : blockOf r i = blockOf r j) (hne : i ≠ j) :
    ValuePair w i j := by
  have forward {a b : Pos m} (hab : a < b) (hh : blockOf r r < blockOf r a)
      (heq : blockOf r a = blockOf r b) : ValuePair w a b := by
    rcases blockOf_ordered_pair hr hab heq with ⟨ha, hba⟩
    have hodd : a.val % 2 = 1 := by
      have hhead : (blockHead r (blockOf r a)).val = 2 * (blockOf r a).val - 1 := by
        simp [blockHead, hh]
      have hval : a.val = (blockHead r (blockOf r a)).val := congrArg Fin.val ha
      have hlt : (blockOf r r).val < (blockOf r a).val := hh
      omega
    exact valuePair_of_start hw (.inr ⟨lt_of_le_of_lt hsr ((blockOf_right_iff hr).mp hh), hodd⟩) hba
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact forward hij h he
  · exact (forward hji (he ▸ h) he.symm).symm

end D5.S3.Combinatorics.Permutation.WachsWeakOrder
