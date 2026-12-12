/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeSourceWord
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeSourceWord
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zero gaps between ordered ones characterize rotations of binary words. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import D5.S1.Words.ZeroCyclicEqualization.KawabeCyclicGapOrder
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

set_option autoImplicit false

open Finset
open D5.S1.Words.AssociatedMersenne.CircularWords
  (cycAdd cycAdd_val cycAdd_zero cycAdd_assoc cycAdd_inj offset offset_lt cycAdd_offset)
open scoped BigOperators

namespace Kawabe.CyclicGapOrder

variable {n w : ℕ}

/-- Circular addition is compatible with the additive group of positions. -/
theorem cycAdd_eq_add [NeZero n] (a b : Fin n) :
    cycAdd a b.val = a + b := rfl

theorem cycAdd_translate [NeZero n] (a s : Fin n) (k : ℕ) :
    cycAdd (a + s) k = cycAdd a k + s := by
  have h (b : Fin n) : cycAdd b k = b + Fin.ofNat n k := by
    apply Fin.ext
    simp [cycAdd_val, Fin.add_def, Nat.add_mod_mod]
  simp only [h]
  ac_rfl

/-- The positions of ones in original linear order. -/
def ones (u : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun t => u t = true

/-- The position of the zero-based indexed one, in increasing order. -/
def oneAt {u : Fin n → Bool} (hu : weight u = w) : Fin w ↪o Fin n :=
  (ones u).orderEmbOfFin hu

theorem oneAt_bit {u : Fin n → Bool} (hu : weight u = w) (i : Fin w) :
    u (oneAt hu i) = true :=
  (mem_filter.mp (orderEmbOfFin_mem (ones u) hu i)).2

theorem exists_oneAt {u : Fin n → Bool} (hu : weight u = w) {t : Fin n}
    (ht : u t = true) : ∃ i, oneAt hu i = t := by
  have h : t ∈ Set.range (oneAt hu) := by
    change t ∈ Set.range (((ones u).orderEmbOfFin hu) : Fin w → Fin n)
    rw [range_orderEmbOfFin (ones u) (show (ones u).card = w from hu)]
    simp [ones, ht]
  exact h

theorem prefixCount_eq_count_indices {u : Fin n → Bool} (hu : weight u = w) (t : Fin n) :
    prefixCount u t = (univ.filter fun i : Fin w => oneAt hu i ≤ t).card := by
  change ((Iic t).filter fun a => u a = true).card = _
  symm
  apply card_bij (fun i _ => oneAt hu i)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp [hi, oneAt_bit]
  · intro i _ j _ h
    exact (oneAt hu).injective h
  · intro a ha
    simp only [mem_filter, mem_Iic] at ha
    obtain ⟨i, rfl⟩ := exists_oneAt hu ha.2
    exact ⟨i, by simpa using ha.1, rfl⟩

theorem prefixCount_le_weight (u : Fin n → Bool) (t : Fin n) :
    prefixCount u t ≤ weight u := by
  rw [prefixCount_eq_count_indices rfl]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem prefixCount_eq_at_one {u : Fin n → Bool} (hu : weight u = w) (i : Fin w) :
    prefixCount u (oneAt hu i) = i.val + 1 := by
  rw [prefixCount_eq_count_indices hu]
  have h : (univ.filter fun j => oneAt hu j ≤ oneAt hu i) = Iic i := by
    ext j
    simp
  rw [h, Fin.card_Iic]

theorem oneAt_le_iff_prefix {u : Fin n → Bool} (hu : weight u = w) (i : Fin w)
    (t : Fin n) : oneAt hu i ≤ t ↔ i.val < prefixCount u t := by
  rw [prefixCount_eq_count_indices hu]
  constructor
  · intro h
    have hi : Iic i ⊆ univ.filter fun j => oneAt hu j ≤ t := by
      intro j hj
      simpa using ((oneAt hu).monotone (mem_Iic.mp hj)).trans h
    have hc := card_le_card hi
    rw [Fin.card_Iic] at hc
    omega
  · intro h
    by_contra hlt
    have hi : (univ.filter fun j => oneAt hu j ≤ t) ⊆ Iio i := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      exact mem_Iio.mpr ((oneAt hu).lt_iff_lt.mp (lt_of_le_of_lt hj (lt_of_not_ge hlt)))
    have hc := card_le_card hi
    rw [Fin.card_Iio] at hc
    omega

theorem gapIndex_val_cases [NeZero w] {u : Fin n → Bool} (hu : weight u = w) (t : Fin n) :
    (gapIndex w u t).val =
      if prefixCount u t = 0 then w - 1 else prefixCount u t - 1 := by
  have hp : 0 < w := NeZero.pos w
  have hb : prefixCount u t ≤ w := hu ▸ prefixCount_le_weight u t
  unfold gapIndex
  rw [cycAdd_val]
  by_cases hz : prefixCount u t = 0
  · rw [ite_eq_left hz, hz, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hz, show w - 1 + prefixCount u t = (prefixCount u t - 1) + w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem gapIndex_oneAt [NeZero w] {u : Fin n → Bool} (hu : weight u = w) (i : Fin w) :
    gapIndex w u (oneAt hu i) = i := by
  apply Fin.ext
  rw [gapIndex_val_cases hu, prefixCount_eq_at_one hu]
  simp

/-- The original positions belonging to the gap block, including its initial one. -/
def gapBlock (w : ℕ) [NeZero w] (u : Fin n → Bool) (i : Fin w) : Finset (Fin n) :=
  univ.filter fun t => gapIndex w u t = i

/-- Zeros of the original word in each gap. -/
def gapZeros (w : ℕ) [NeZero w] (u : Fin n → Bool) (i : Fin w) : ℕ :=
  ((gapBlock w u i).filter fun t => u t = false).card

theorem gapBlock_eq_arc [NeZero w] {u : Fin n → Bool} (hu : weight u = w)
    (i : Fin w) :
    gapBlock w u i =
      if hi : i.val + 1 < w then Ico (oneAt hu i) (oneAt hu ⟨i.val + 1, hi⟩)
      else Ici (oneAt hu i) ∪ Iio (oneAt hu ⟨0, NeZero.pos w⟩) := by
  ext t
  simp only [gapBlock, mem_filter, mem_univ, true_and, ← Fin.val_inj, gapIndex_val_cases hu]
  have hb : prefixCount u t ≤ w := hu ▸ prefixCount_le_weight u t
  have hi := i.isLt
  by_cases hs : i.val + 1 < w
  · rw [dite_eq_left hs]
    simp only [mem_Ico, oneAt_le_iff_prefix hu, ← not_le]
    split <;> omega
  · rw [dite_eq_right hs]
    simp only [mem_union, mem_Ici, mem_Iio, oneAt_le_iff_prefix hu, ← not_le]
    split <;> omega

theorem gapBlock_card [NeZero w] {u : Fin n → Bool} (hu : weight u = w) (i : Fin w) :
    (gapBlock w u i).card = 1 + gapZeros w u i := by
  let s := gapBlock w u i
  have ht : s.filter (fun t => u t = true) = {oneAt hu i} := by
    ext t
    simp only [s, gapBlock, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hgap, ht⟩
      obtain ⟨j, rfl⟩ := exists_oneAt hu ht
      rw [gapIndex_oneAt hu] at hgap
      rw [hgap]
    · rintro rfl
      exact ⟨gapIndex_oneAt hu i, oneAt_bit hu i⟩
  have hzero : s.filter (fun t => ¬ u t = true) = s.filter (fun t => u t = false) := by
    ext t
    cases u t <;> simp
  rw [← card_filter_add_card_filter_not (s := s) (p := fun t => u t = true), ht, hzero,
    card_singleton]
  rfl

theorem gapZeros_sum [NeZero w] {u : Fin n → Bool} (hu : weight u = w) :
    ∑ i, gapZeros w u i = n - w := by
  let s := univ.filter (fun t : Fin n => u t = false)
  have hf (i : Fin w) : (gapBlock w u i).filter (fun t => u t = false) =
      s.filter (fun t => gapIndex w u t = i) := by
    ext t
    simp [s, gapBlock, and_comm]
  simp_rw [gapZeros, hf]
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun t _ => mem_univ (gapIndex w u t))]
  have hzero : univ.filter (fun t : Fin n => ¬ u t = true) = s := by
    ext t
    cases u t <;> simp [s]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (p := fun t => u t = true)
  rw [← weight, hu, hzero, card_univ, Fintype.card_fin] at h
  omega

/-- Positive forward distance, taking a full circuit for equal endpoints. -/
def forwardLength (a b : Fin n) : ℕ :=
  if a < b then b.val - a.val else n - a.val + b.val

private theorem cycAdd_val_of_sum_lt (a : Fin n) (k : ℕ) (hk : a.val + k < n) :
    (cycAdd a k).val = a.val + k := by
  rw [cycAdd_val, Nat.mod_eq_of_lt hk]

private theorem cycAdd_val_of_sum_ge (a : Fin n) (k : ℕ) (hk : n ≤ a.val + k)
    (hk' : a.val + k < n + n) : (cycAdd a k).val = a.val + k - n := by
  rw [cycAdd_val, show a.val + k = (a.val + k - n) + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel]

theorem forwardLength_le (a b : Fin n) : forwardLength a b ≤ n := by
  have ha := a.isLt
  have hb := b.isLt
  unfold forwardLength
  split
  · omega
  · rename_i h
    have h' : b.val ≤ a.val := le_of_not_gt h
    omega

theorem cycAdd_forwardLength (a b : Fin n) : cycAdd a (forwardLength a b) = b := by
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  unfold forwardLength
  split
  · rename_i h
    have h' : a.val < b.val := h
    rw [cycAdd_val_of_sum_lt _ _ (by omega)]
    omega
  · rw [cycAdd_val_of_sum_ge _ _ (by omega) (by omega)]
    omega

private theorem finRotate_val_cases [NeZero w] (i : Fin w) :
    (finRotate w i).val = if i.val + 1 < w then i.val + 1 else 0 := by
  cases w with
  | zero => exact Fin.elim0 i
  | succ w =>
    rw [coe_finRotate]
    by_cases hi : i = Fin.last w
    · subst i
      simp
    · have hlt : i.val < w := by
        have hb := i.isLt
        have hne : i.val ≠ w := fun h => hi (Fin.ext h)
        omega
      simp [hi, show i.val + 1 < w + 1 by omega]

/-- The size of the gap block gives the distance to the next indexed one. -/
theorem gapBlock_card_forwardLength [NeZero w] {u : Fin n → Bool} (hu : weight u = w)
    (i : Fin w) : (gapBlock w u i).card = forwardLength (oneAt hu i) (oneAt hu (finRotate w i)) := by
  rw [gapBlock_eq_arc hu]
  by_cases h : i.val + 1 < w
  · have hs : finRotate w i = ⟨i.val + 1, h⟩ := Fin.ext (by rw [finRotate_val_cases]; simp [h])
    rw [dite_eq_left h, hs, Fin.card_Ico, forwardLength, ite_eq_left]
    exact (oneAt hu).strictMono (show i.val < i.val + 1 by omega)
  · have hs : finRotate w i = ⟨0, NeZero.pos w⟩ := Fin.ext (by rw [finRotate_val_cases]; simp [h])
    have hle : oneAt hu ⟨0, NeZero.pos w⟩ ≤ oneAt hu i :=
      (oneAt hu).monotone (Nat.zero_le i.val)
    have hd : Disjoint (Ici (oneAt hu i)) (Iio (oneAt hu ⟨0, NeZero.pos w⟩)) := by
      apply disjoint_left.mpr
      intro t ht ht'
      exact (mem_Iio.mp ht').not_ge (hle.trans (mem_Ici.mp ht))
    rw [dite_eq_right h, hs, card_union_of_disjoint hd, Fin.card_Ici, Fin.card_Iio, forwardLength,
      ite_eq_right hle.not_gt]

private theorem add_in_gapBlock [NeZero w] {u : Fin n → Bool} (hu : weight u = w)
    (i : Fin w) {k : ℕ} (hk : k < (gapBlock w u i).card) :
    cycAdd (oneAt hu i) k ∈ gapBlock w u i := by
  have hd := gapBlock_card_forwardLength hu i
  rw [gapBlock_eq_arc hu]
  by_cases hi : i.val + 1 < w
  · let j : Fin w := ⟨i.val + 1, hi⟩
    have hs : finRotate w i = j := Fin.ext (by rw [finRotate_val_cases]; simp [j, hi])
    have hlt : oneAt hu i < oneAt hu j := (oneAt hu).strictMono (show i.val < j.val by
      simp [j])
    rw [hs, forwardLength, ite_eq_left hlt] at hd
    have hlt' : (oneAt hu i).val < (oneAt hu j).val := hlt
    have hj := (oneAt hu j).isLt
    have hv := cycAdd_val_of_sum_lt (oneAt hu i) k (by omega)
    rw [dite_eq_left hi, mem_Ico]
    change (oneAt hu i).val ≤ _ ∧ _ < (oneAt hu j).val
    omega
  · let j : Fin w := ⟨0, NeZero.pos w⟩
    have hs : finRotate w i = j := Fin.ext (by rw [finRotate_val_cases]; simp [j, hi])
    have hj : oneAt hu j ≤ oneAt hu i := (oneAt hu).monotone (Nat.zero_le i.val)
    have hj' : (oneAt hu j).val ≤ (oneAt hu i).val := hj
    have hp := (oneAt hu i).isLt
    rw [hs, forwardLength, ite_eq_right hj.not_gt] at hd
    rw [dite_eq_right hi, mem_union, mem_Ici, mem_Iio]
    change (oneAt hu i).val ≤ _ ∨ _ < (oneAt hu j).val
    by_cases hl : (oneAt hu i).val + k < n
    · rw [cycAdd_val_of_sum_lt _ _ hl]
      omega
    · rw [cycAdd_val_of_sum_ge _ _ (by omega) (by omega)]
      omega

theorem nextOne_eq_cycAdd [NeZero w] {u : Fin n → Bool} (hu : weight u = w) (i : Fin w) :
    cycAdd (oneAt hu i) (1 + gapZeros w u i) = oneAt hu (finRotate w i) := by
  rw [← gapBlock_card hu, gapBlock_card_forwardLength hu, cycAdd_forwardLength]

/-- Positive displacements smaller than the next-one distance stay strictly in the zero gap. -/
theorem bit_eq_false_before_nextOne [NeZero w] {u : Fin n → Bool} (hu : weight u = w)
    (i : Fin w) {k : ℕ} (hk₀ : 0 < k) (hk : k < 1 + gapZeros w u i) :
    u (cycAdd (oneAt hu i) k) = false := by
  rw [← gapBlock_card hu] at hk
  have hm := add_in_gapBlock hu i hk
  simp only [gapBlock, mem_filter, mem_univ, true_and] at hm
  by_contra hb
  have ht : u (cycAdd (oneAt hu i) k) = true := by simpa using hb
  obtain ⟨j, hj⟩ := exists_oneAt hu ht
  rw [← hj, gapIndex_oneAt hu] at hm
  subst j
  have hle := gapBlock_card_forwardLength hu i ▸ forwardLength_le (oneAt hu i) (oneAt hu (finRotate w i))
  have hn : 0 < n := Nat.zero_lt_of_lt (oneAt hu i).isLt
  have hsame : cycAdd (oneAt hu i) 0 = cycAdd (oneAt hu i) k := by simpa [cycAdd_zero] using hj
  have heq := (cycAdd_inj (oneAt hu i) hn (by omega)).mp hsame
  omega

/-- Rotation by a position displacement, in the direction from the first word to the second. -/
def RotationBy [NeZero n] (u v : Fin n → Bool) (s : Fin n) : Prop :=
  ∀ t, v (t + s) = u t

/-- Matching the initial one to the indexed one at offset `r` forces the whole gap alignment. -/
theorem rotationAt_iff_gapZeros [NeZero n] [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) (r : Fin w) :
    (∃ s, RotationBy u v s ∧ oneAt hv r = oneAt hu 0 + s) ↔
      ∀ i, gapZeros w u i = gapZeros w v (i + r) := by
  have hstep (i r : Fin w) : finRotate w i + r = finRotate w (i + r) := by
    simp only [finRotate_apply]
    ac_rfl
  have induction_step (P : Fin w → Prop) (h0 : P ⟨0, NeZero.pos w⟩)
      (hs : ∀ i, P i → P (finRotate w i)) : ∀ i, P i := by
    intro i
    obtain ⟨k, hk⟩ := i
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hk' : k < w := by omega
      have he : finRotate w ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := Fin.ext (by
        rw [finRotate_val_cases]; simp [hk])
      exact he ▸ hs ⟨k, hk'⟩ (ih hk')
  constructor
  · rintro ⟨s, hs, hr⟩
    have step (i : Fin w) (hi : oneAt hv (i + r) = oneAt hu i + s) :
        gapZeros w u i = gapZeros w v (i + r) ∧
          oneAt hv (finRotate w i + r) = oneAt hu (finRotate w i) + s := by
      have bits (k : ℕ) : v (cycAdd (oneAt hv (i + r)) k) = u (cycAdd (oneAt hu i) k) := by
        rw [hi, cycAdd_translate, hs]
      have ua : u (cycAdd (oneAt hu i) (1 + gapZeros w u i)) = true := by
        rw [nextOne_eq_cycAdd hu, oneAt_bit hu]
      have vb : v (cycAdd (oneAt hv (i + r)) (1 + gapZeros w v (i + r))) = true := by
        rw [nextOne_eq_cycAdd hv, oneAt_bit hv]
      have he : gapZeros w u i = gapZeros w v (i + r) := by
        rcases lt_trichotomy (gapZeros w u i) (gapZeros w v (i + r)) with hlt | he | hgt
        · have hh := bit_eq_false_before_nextOne hv (i + r) (k := 1 + gapZeros w u i)
            (by omega) (by omega)
          rw [bits, ua] at hh
          contradiction
        · exact he
        · have hh := bit_eq_false_before_nextOne hu i (k := 1 + gapZeros w v (i + r))
            (by omega) (by omega)
          rw [bits, hh] at vb
          contradiction
      refine ⟨he, ?_⟩
      rw [hstep, ← nextOne_eq_cycAdd hv, ← he, hi, cycAdd_translate, nextOne_eq_cycAdd hu]
    have hmatch := induction_step (fun i => oneAt hv (i + r) = oneAt hu i + s)
      (by simpa using hr) (fun i hi => (step i hi).2)
    exact fun i => (step i (hmatch i)).1
  · intro hr
    let s := oneAt hv r - oneAt hu 0
    have hmatch := induction_step (fun i => oneAt hv (i + r) = oneAt hu i + s)
      (by simp [s, sub_eq_add_neg, add_comm])
      (by
        intro i hi
        rw [hstep, ← nextOne_eq_cycAdd hv, ← hr, hi, cycAdd_translate, nextOne_eq_cycAdd hu])
    refine ⟨s, fun t => ?_, by simp [s, sub_eq_add_neg]⟩
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro ht
      obtain ⟨j, hj⟩ := exists_oneAt hv ht
      have he := hmatch (j - r)
      rw [sub_add_cancel, hj, add_right_cancel_iff] at he
      rw [he, oneAt_bit hu]
    · intro ht
      obtain ⟨i, rfl⟩ := exists_oneAt hu ht
      rw [← hmatch, oneAt_bit hv]

/-- A positive-weight word rotates exactly when some offset matches the entire cyclic gap profile. -/
theorem rotation_iff_gapZeros [NeZero n] [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) :
    (∃ s, RotationBy u v s) ↔ ∃ r : Fin w, ∀ i, gapZeros w u i = gapZeros w v (i + r) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨r, hr⟩ := exists_oneAt hv (show v (oneAt hu 0 + s) = true by
      rw [hs, oneAt_bit hu])
    exact ⟨r, (rotationAt_iff_gapZeros hu hv r).mp ⟨s, hs, hr⟩⟩
  · rintro ⟨r, hr⟩
    obtain ⟨s, hs, _⟩ := (rotationAt_iff_gapZeros hu hv r).mpr hr
    exact ⟨s, hs⟩

end Kawabe.CyclicGapOrder
