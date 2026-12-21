/- GID: D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/BallotLabels
   generality: G
   mirror-B: D5/B/S3/Combinatorics/InversionSeq/KangKimKimSeo/BallotLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/kang2026avoiding]
   utility: none
   digest: Reflection pairs negative labels with excluded positive labels, and finite cancellation removes a common summand. -/

import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SignedWords
import Mathlib.Logic.Equiv.Option

/-! Reflection pairs negative labels with excluded positive labels, and finite cancellation removes a common summand. -/

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
open Finset BigOperators

abbrev Stars (U L : ℕ) := (univ : Finset (Fin U)).powersetCard L

/-- A chosen position contributes −r, and an unchosen position contributes +1. -/
def labelHeight {U : ℕ} (r : ℕ) (A : Finset (Fin U)) (k : ℕ) : ℤ :=
  (k : ℤ) - (r+1 : ℤ) * ((A.filter fun i => i.val < k).card : ℤ)

def Ballot {U : ℕ} (r : ℕ) (A : Finset (Fin U)) : Prop :=
  ∀ k ≤ U, 0 ≤ labelHeight r A k

private theorem labelHeight_zero {U r : ℕ} (A : Finset (Fin U)) :
    labelHeight r A 0 = 0 := by simp [labelHeight]

private theorem labelHeight_end {U r : ℕ} (A : Finset (Fin U)) :
    labelHeight r A U = (U : ℤ) - (r+1 : ℤ) * A.card := by
  simp [labelHeight]

private theorem labelHeight_insert {U r : ℕ} {A : Finset (Fin U)} {i : Fin U}
    (hi : i ∉ A) (k : ℕ) :
    labelHeight r (insert i A) k =
      labelHeight r A k - if i.val < k then (r+1 : ℤ) else 0 := by
  by_cases h : i.val < k
  · rw [labelHeight, labelHeight, filter_insert, ite_eq_left h,
      card_insert_of_notMem (fun hm => hi (mem_filter.mp hm).1), ite_eq_left h]
    push_cast
    ring
  · simp [labelHeight, filter_insert, h]

private theorem labelHeight_step {U r : ℕ} (A : Finset (Fin U)) (i : Fin U) :
    labelHeight r A (i.val+1) = labelHeight r A i.val +
      if i ∈ A then -(r : ℤ) else 1 := by
  have hf : A.filter (fun j => j.val < i.val+1) =
      if i ∈ A then insert i (A.filter (fun j => j.val < i.val)) else
        A.filter (fun j => j.val < i.val) := by
    ext j
    by_cases hij : j = i
    · subst j
      by_cases hi : i ∈ A <;> simp [hi]
    · have hlt : j ≤ i ↔ j < i := ⟨fun h => lt_of_le_of_ne h hij, le_of_lt⟩
      by_cases hi : i ∈ A <;> simp [hi, hij, hlt]
  simp only [labelHeight, hf]
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi, ite_eq_left hi, card_insert_of_notMem (by simp)]
    push_cast
    ring
  · rw [ite_eq_right hi, ite_eq_right hi]
    push_cast
    ring

private def low {U : ℕ} (r : ℕ) (A : Finset (Fin U)) (k : ℕ) : ℤ :=
  ((range (k+1)).image (labelHeight r A)).min' ⟨labelHeight r A 0, mem_image.mpr ⟨0, by simp, rfl⟩⟩

private theorem low_le {U r : ℕ} (A : Finset (Fin U)) {i k : ℕ} (hi : i ≤ k) :
    low r A k ≤ labelHeight r A i :=
  min'_le _ _ (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩)

private theorem low_attained {U r : ℕ} (A : Finset (Fin U)) (k : ℕ) :
    ∃ i ≤ k, labelHeight r A i = low r A k := by
  obtain ⟨i,hi,he⟩ := mem_image.mp (min'_mem _ _ : low r A k ∈
    (range (k+1)).image (labelHeight r A))
  exact ⟨i, by have := mem_range.mp hi; omega, he⟩

private theorem low_nonpos {U r : ℕ} (A : Finset (Fin U)) (k : ℕ) :
    low r A k ≤ 0 := by simpa [labelHeight_zero] using low_le (r := r) A (Nat.zero_le k)

private theorem low_insert_before {U r : ℕ} {A : Finset (Fin U)} {i : Fin U}
    (hi : i ∉ A) : low r (insert i A) i.val = low r A i.val := by
  have he (k : ℕ) (hk : k ≤ i.val) :
      labelHeight r (insert i A) k = labelHeight r A k := by
    simp [labelHeight_insert hi, Nat.not_lt.mpr hk]
  obtain ⟨a,ha,hea⟩ := low_attained (r := r) A i.val
  obtain ⟨b,hb,heb⟩ := low_attained (r := r) (insert i A) i.val
  apply le_antisymm
  · rw [← hea, ← he a ha]
    exact low_le _ ha
  · rw [← heb, he b hb]
    exact low_le _ hb

private abbrev BadStars (r U L : ℕ) := {A : Stars U L // ¬ Ballot r A.val}

abbrev NegativeLabels (r U L : ℕ) := {_p : Fin r × Stars U (L-1) // 0 < L}
abbrev PositiveLabels (h U L : ℕ) := Fin h × Stars U L

def SurvivingLabels (h r U L : ℕ) :=
  {p : PositiveLabels h U L // p.1.val ≠ 0 ∨ Ballot r p.2.val}

variable {r U L : ℕ}

/-- The cut is the last prefix below the minimum plus the negative label's color. -/
private def cutSet (A : Finset (Fin U)) (a : Fin r) : Finset ℕ :=
  (range (U+1)).filter fun k => labelHeight r A k < low r A U + (a.val : ℤ) + 1

private theorem cut_nonempty (A : Finset (Fin U)) (a : Fin r) :
    (cutSet A a).Nonempty := by
  obtain ⟨k,hk,he⟩ := low_attained (r := r) A U
  exact ⟨k, mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [he]; omega⟩⟩

private def cut (A : Finset (Fin U)) (a : Fin r) : ℕ :=
  (cutSet A a).max' (cut_nonempty A a)

private theorem cut_mem (A : Finset (Fin U)) (a : Fin r) :
    cut A a ∈ cutSet A a := max'_mem _ _

private theorem cut_lt {A : Finset (Fin U)} (a : Fin r) (hend : (r : ℤ) ≤ labelHeight r A U) :
    cut A a < U := by
  have hm := mem_filter.mp (cut_mem A a)
  have hle := mem_range.mp hm.1
  have hmin := low_nonpos (r := r) A U
  have ha := a.isLt
  by_contra! hnot
  have he : cut A a = U := by omega
  rw [he] at hm
  omega

private theorem cut_after {A : Finset (Fin U)} (a : Fin r) {k : ℕ}
    (h : cut A a < k) (hk : k ≤ U) :
    low r A U + (a.val : ℤ) + 1 ≤ labelHeight r A k := by
  by_contra! hn
  exact (Nat.not_le_of_lt h) (le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hn⟩))

private theorem cut_step {A : Finset (Fin U)} (a : Fin r) (h : cut A a < U) :
    (⟨cut A a,h⟩ : Fin U) ∉ A ∧
      labelHeight r A (cut A a + 1) = low r A U + (a.val : ℤ) + 1 := by
  have h1 := (mem_filter.mp (cut_mem A a)).2
  have h2 := cut_after (A := A) a (Nat.lt_succ_self (cut A a)) (by omega)
  change low r A U + (a.val : ℤ) + 1 ≤ labelHeight r A (cut A a + 1) at h2
  have hs := labelHeight_step (r := r) A ⟨cut A a,h⟩
  change labelHeight r A (cut A a+1) = labelHeight r A (cut A a) +
    (if (⟨cut A a,h⟩ : Fin U) ∈ A then -(r : ℤ) else 1) at hs
  by_cases hm : (⟨cut A a,h⟩ : Fin U) ∈ A
  · simp only [hm, ite_true] at hs
    exact False.elim (by omega)
  · simp only [hm, ite_false] at hs
    exact ⟨hm, by omega⟩

private theorem cut_low {A : Finset (Fin U)} (a : Fin r) :
    low r A (cut A a) = low r A U := by
  obtain ⟨k,hk,he⟩ := low_attained (r := r) A U
  have hmem : k ∈ cutSet A a := mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [he]; omega⟩
  obtain ⟨j,hj,hj'⟩ := low_attained (r := r) A (cut A a)
  have hcut := mem_range.mp (mem_filter.mp (cut_mem A a)).1
  exact le_antisymm (he ▸ low_le A (le_max' _ _ hmem))
    (hj' ▸ low_le A (by omega : j ≤ U))

private theorem end_negative (hbound : (r+1)*L ≤ U+1) (p : NegativeLabels r U L) :
    (r : ℤ) ≤ labelHeight r p.val.2.val U := by
  have hc := (mem_powersetCard.mp p.val.2.property).2
  rw [labelHeight_end, hc]
  have he : (L - 1).succ = L := by have := p.property; omega
  have hb : (r+1) * (L-1) + (r+1) ≤ U+1 := by
    rw [← Nat.mul_succ, he]
    exact hbound
  have hn : r + (r+1)*(L-1) ≤ U := by omega
  have hi : (↑(r + (r+1)*(L-1)) : ℤ) ≤ U := by exact_mod_cast hn
  push_cast at hi
  omega

private theorem not_ballot_iff_low {A : Finset (Fin U)} :
    ¬ Ballot r A ↔ low r A U < 0 := by
  constructor
  · intro h
    by_contra! hn
    exact h (fun k hk => hn.trans (low_le A hk))
  · intro h hB
    obtain ⟨k,hk,he⟩ := low_attained (r := r) A U
    exact (not_lt_of_ge (hB k hk)) (he ▸ h)

private theorem firstLow_exists (A : Finset (Fin U)) :
    ∃ k, k ≤ U ∧ labelHeight r A k = low r A U := by
  obtain ⟨k,hk,he⟩ := low_attained (r := r) A U
  exact ⟨k,hk,he⟩

private def firstLow (A : Finset (Fin U)) (r : ℕ) : ℕ := Nat.find (firstLow_exists (r := r) A)

private theorem firstLow_spec (A : Finset (Fin U)) :
    firstLow A r ≤ U ∧ labelHeight r A (firstLow A r) = low r A U := Nat.find_spec (firstLow_exists (r := r) A)

private theorem firstLow_pos {A : Finset (Fin U)} (h : low r A U < 0) : 0 < firstLow A r := by
  have hs := (firstLow_spec (r := r) A).2
  by_contra! hn
  rw [show firstLow A r = 0 by omega, labelHeight_zero] at hs
  omega

private theorem firstLow_before {A : Finset (Fin U)} {k : ℕ} (hk : k < firstLow A r) :
    low r A U < labelHeight r A k := by
  have hs := (firstLow_spec (r := r) A).1
  apply lt_of_le_of_ne (low_le A (by omega))
  intro he
  exact Nat.find_min (firstLow_exists (r := r) A) hk ⟨by omega, he.symm⟩

private theorem firstLow_eq {A : Finset (Fin U)} {k : ℕ} (hk : k ≤ U)
    (hmin : ∀ j ≤ U, labelHeight r A k ≤ labelHeight r A j)
    (hearly : ∀ j < k, labelHeight r A k < labelHeight r A j) :
    firstLow A r = k := by
  obtain ⟨l,hl,he⟩ := low_attained (r := r) A U
  have hn : labelHeight r A k = low r A U :=
    le_antisymm (he ▸ hmin l hl) (low_le A hk)
  apply le_antisymm (Nat.find_min' _ ⟨hk,hn⟩)
  by_contra! he
  exact (not_lt_of_ge (low_le A hk)) ((firstLow_spec (r := r) A).2 ▸ hearly _ he)

private def addStar (hbound : (r+1)*L ≤ U+1) (p : NegativeLabels r U L) :
    BadStars r U L := by
  rcases p with ⟨⟨a,A⟩,hL⟩
  have h : cut A.val a < U := cut_lt a (end_negative hbound ⟨(a,A),hL⟩)
  let i : Fin U := ⟨cut A.val a,h⟩
  have hi := (cut_step (A := A.val) a h).1
  refine ⟨⟨insert i A.val, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩⟩, ?_⟩
  · rw [card_insert_of_notMem hi, (mem_powersetCard.mp A.property).2]
    omega
  · intro hb
    have he := hb (i.val+1) (by exact h)
    rw [labelHeight_insert hi, ite_eq_left (Nat.lt_succ_self _), (cut_step (A := A.val) a h).2] at he
    have hm := low_nonpos (r := r) A.val U
    have ha := a.isLt
    omega

private theorem addStar_firstLow (hbound : (r+1)*L ≤ U+1) (p : NegativeLabels r U L) :
    firstLow (addStar hbound p).val.val r = cut p.val.2.val p.val.1 + 1 := by
  rcases p with ⟨⟨a,A⟩,hL⟩
  have h : cut A.val a < U := cut_lt a (end_negative hbound ⟨(a,A),hL⟩)
  let i : Fin U := ⟨cut A.val a,h⟩
  have hi := (cut_step (A := A.val) a h).1
  change firstLow (insert i A.val) r = i.val + 1
  have he : labelHeight r (insert i A.val) (i.val+1) =
      low r A.val U + (a.val : ℤ) - r := by
    rw [labelHeight_insert hi, ite_eq_left (Nat.lt_succ_self _), (cut_step (A := A.val) a h).2]
    omega
  have earlier (j : ℕ) (hj : j < i.val+1) :
      labelHeight r (insert i A.val) (i.val+1) < labelHeight r (insert i A.val) j := by
    rw [he, labelHeight_insert hi, ite_eq_right (by omega : ¬ i.val < j), sub_zero]
    have hm := low_le (r := r) A.val (show j ≤ U by
      change j < cut A.val a + 1 at hj
      omega)
    have ha := a.isLt
    omega
  refine firstLow_eq (by exact h) (fun j hj => ?_) earlier
  by_cases hj' : j < i.val+1
  · exact (earlier j hj').le
  · have hj'' : i.val < j := by omega
    rw [he, labelHeight_insert hi, ite_eq_left hj'']
    have ha := cut_after a hj'' hj
    omega

private def badIndex (A : BadStars r U L) : Fin U :=
  ⟨firstLow A.val.val r - 1, by
    have h := firstLow_pos ((not_ballot_iff_low (r := r)).mp A.property)
    have h' := (firstLow_spec (r := r) A.val.val).1
    omega⟩

private theorem badIndex_succ (A : BadStars r U L) :
    (badIndex A).val + 1 = firstLow A.val.val r := by
  have h := firstLow_pos ((not_ballot_iff_low (r := r)).mp A.property)
  change firstLow A.val.val r - 1 + 1 = _
  omega

private theorem badIndex_mem (A : BadStars r U L) : badIndex A ∈ A.val.val := by
  have h := firstLow_before (r := r) (A := A.val.val) (by
    rw [← badIndex_succ A]; exact Nat.lt_succ_self _)
  have hs := labelHeight_step (r := r) A.val.val (badIndex A)
  rw [badIndex_succ, (firstLow_spec (r := r) A.val.val).2] at hs
  by_contra hn
  rw [ite_eq_right hn] at hs
  omega

private theorem dropHeight (A : BadStars r U L) :
    let color := low r A.val.val U - low r A.val.val (badIndex A).val + (r : ℤ)
    0 ≤ color ∧ color < r := by
  have hs := labelHeight_step (r := r) A.val.val (badIndex A)
  rw [ite_eq_left (badIndex_mem A), badIndex_succ, (firstLow_spec (r := r) A.val.val).2] at hs
  have hle := low_le (r := r) A.val.val (Nat.le_refl (badIndex A).val)
  obtain ⟨k,hk,he⟩ := low_attained (r := r) A.val.val (badIndex A).val
  have hlt := firstLow_before (r := r) (A := A.val.val) (k := k) (by
    rw [← badIndex_succ A]; omega)
  dsimp
  omega

/-- Erase the step that first attained the global minimum and recover its color
from the amount by which that step lowered the running minimum. -/
private def dropStar (A : BadStars r U L) : NegativeLabels r U L := by
  let color := low r A.val.val U - low r A.val.val (badIndex A).val + (r : ℤ)
  have hc := dropHeight A
  change 0 ≤ color ∧ color < r at hc
  have ha := (mem_powersetCard.mp A.val.property).2
  refine ⟨(⟨color.toNat, by omega⟩,⟨A.val.val.erase (badIndex A),
      mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem (badIndex_mem A), ha]⟩⟩), ?_⟩
  have hp := card_pos.mpr ⟨badIndex A, badIndex_mem A⟩
  omega

private theorem drop_add (hbound : (r+1)*L ≤ U+1) (p : NegativeLabels r U L) :
    dropStar (addStar hbound p) = p := by
  have hi : (badIndex (addStar hbound p)).val = cut p.val.2.val p.val.1 := by
    change firstLow (addStar hbound p).val.val r - 1 = _
    rw [addStar_firstLow]
    omega
  rcases p with ⟨⟨a,A⟩,hL⟩
  have h : cut A.val a < U := cut_lt a (end_negative hbound ⟨(a,A),hL⟩)
  let i : Fin U := ⟨cut A.val a,h⟩
  have hii := (cut_step (A := A.val) a h).1
  have hindex : badIndex (addStar hbound ⟨(a,A),hL⟩) = i := Fin.ext hi
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    change (low r (insert i A.val) U -
      low r (insert i A.val) (badIndex (addStar hbound ⟨(a,A),hL⟩)).val + (r : ℤ)).toNat = a.val
    rw [hindex, low_insert_before hii, cut_low]
    have hm := (firstLow_spec (r := r) (insert i A.val)).2
    change labelHeight r (insert i A.val) (firstLow (addStar hbound ⟨(a,A),hL⟩).val.val r) =
      low r (insert i A.val) U at hm
    rw [addStar_firstLow] at hm
    rw [← hm, labelHeight_insert hii, ite_eq_left (Nat.lt_succ_self _), (cut_step (A := A.val) a h).2]
    omega
  · apply Subtype.ext
    change (insert i A.val).erase (badIndex (addStar hbound ⟨(a,A),hL⟩)) = A.val
    rw [hindex, erase_insert hii]

private theorem add_drop (hbound : (r+1)*L ≤ U+1) (A : BadStars r U L) :
    addStar hbound (dropStar A) = A := by
  let i := badIndex A
  let B := A.val.val.erase i
  let a := (dropStar A).val.1
  have hi : i ∈ A.val.val := badIndex_mem A
  have hni : i ∉ B := by simp [B]
  have hA : insert i B = A.val.val := insert_erase hi
  have hearly : ∀ k ≤ i.val, labelHeight r B k = labelHeight r A.val.val k := by
    intro k hk
    rw [← hA, labelHeight_insert hni, ite_eq_right (Nat.not_lt.mpr hk), sub_zero]
  have hlate : ∀ k, i.val < k → labelHeight r B k = labelHeight r A.val.val k + (r+1 : ℤ) := by
    intro k hk
    have he := labelHeight_insert (r := r) hni k
    rw [hA, ite_eq_left hk] at he
    omega
  have hlow : low r B U = low r A.val.val i.val := by
    have hbefore : low r B i.val = low r A.val.val i.val := by
      rw [← low_insert_before (r := r) hni, hA]
    have hm : low r B U ≤ low r B i.val := by
      obtain ⟨k,hk,he⟩ := low_attained (r := r) B i.val
      exact he ▸ low_le B (by have := i.isLt; omega)
    obtain ⟨k,hk,he⟩ := low_attained (r := r) B U
    rw [hbefore] at hm
    apply le_antisymm hm
    rw [← he]
    by_cases hk' : k ≤ i.val
    · rw [hearly k hk']
      exact low_le _ hk'
    · rw [hlate k (by omega)]
      have hB := low_le (r := r) A.val.val hk
      have hd := (dropHeight A).1
      change 0 ≤ low r A.val.val U - low r A.val.val i.val + (r : ℤ) at hd
      omega
  have hcolor : (a.val : ℤ) = low r A.val.val U - low r A.val.val i.val + (r : ℤ) := by
    change (↑((low r A.val.val U - low r A.val.val i.val + (r : ℤ)).toNat) : ℤ) = _
    rw [Int.toNat_of_nonneg (dropHeight A).1]
  have hthreshold : low r B U + (a.val : ℤ) + 1 = low r A.val.val U + (r+1 : ℤ) := by
    rw [hlow, hcolor]
    omega
  have hcut : cut B a = i.val := by
    apply le_antisymm
    · by_contra! hp
      have hm := (mem_filter.mp (cut_mem B a)).2
      rw [hthreshold, hlate _ hp] at hm
      have hle := low_le (r := r) A.val.val (show cut B a ≤ U by
        have := mem_range.mp (mem_filter.mp (cut_mem B a)).1
        omega)
      omega
    · apply le_max'
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by have := i.isLt; omega), ?_⟩
      rw [hthreshold, hearly _ le_rfl]
      have hs := labelHeight_step (r := r) A.val.val i
      rw [ite_eq_left hi, show i.val+1 = firstLow A.val.val r from badIndex_succ A,
        (firstLow_spec (r := r) A.val.val).2] at hs
      omega
  apply Subtype.ext
  apply Subtype.ext
  change insert (⟨cut B a, _⟩ : Fin U) B = A.val.val
  exact (congrArg (fun pos : Fin U => insert pos B) (Fin.ext hcut)).trans hA

/-- The bad zero-mark labels pair with negative labels by adding one star. -/
def negativeBallotEquiv (hbound : (r+1)*L ≤ U+1) : NegativeLabels r U L ≃ BadStars r U L where
  toFun := addStar hbound
  invFun := dropStar
  left_inv := drop_add hbound
  right_inv := add_drop hbound

/-- Partition the ordinary positive labels by the explicit negative-label pairing. -/
noncomputable def ballotLabelsEquiv {h : ℕ} (hh : 0 < h) (hbound : (r+1)*L ≤ U+1) :
    SurvivingLabels h r U L ⊕ NegativeLabels r U L ≃ PositiveLabels h U L := by
  classical
  let p := fun a : PositiveLabels h U L => a.1.val ≠ 0 ∨ Ballot r a.2.val
  let e : BadStars r U L ≃ {a : PositiveLabels h U L // ¬ p a} :=
    { toFun := fun a => ⟨(⟨0,hh⟩,a.val), by simpa [p] using a.property⟩
      invFun := fun a => ⟨a.val.2, (not_or.mp a.property).2⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro a
        have hz : a.val.1.val = 0 := not_not.mp (not_or.mp a.property).1
        exact Subtype.ext (Prod.ext (Fin.ext hz.symm) rfl) }
  exact (Equiv.sumCongr (Equiv.refl _) ((negativeBallotEquiv hbound).trans e)).trans
    (Equiv.sumCompl p)

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
open Finset

private def sumOption (α β : Type) : α ⊕ Option β ≃ Option (α ⊕ β) where
  toFun
    | .inl a => some (.inl a)
    | .inr (some b) => some (.inr b)
    | .inr none => none
  invFun
    | some (.inl a) => .inl a
    | some (.inr b) => .inr (some b)
    | none => .inr none
  left_inv := by rintro (a | (_ | b)) <;> rfl
  right_inv := by rintro (_ | (a | b)) <;> rfl

/-- Remove common labels one at a time. The map bypasses the deleted label
when it is the immediate image. The inverse performs the opposite bypass. -/
def sumRemoveFin {α β : Type} : (n : ℕ) → (α ⊕ Fin n ≃ β ⊕ Fin n) → α ≃ β
  | 0, e => (Equiv.sumEmpty α (Fin 0)).symm.trans (e.trans (Equiv.sumEmpty β (Fin 0)))
  | n+1, e =>
      let ea := (Equiv.sumCongr (Equiv.refl α) (finSuccEquiv n)).trans (sumOption α (Fin n))
      let eb := (Equiv.sumCongr (Equiv.refl β) (finSuccEquiv n)).trans (sumOption β (Fin n))
      sumRemoveFin n (Equiv.removeNone (ea.symm.trans (e.trans eb)))

/-- Cancel a finite common label family using the chosen enumeration only to
set the order in which to delete its labels. -/
noncomputable def sumRemove {α β γ : Type} [Fintype γ] (e : α ⊕ γ ≃ β ⊕ γ) : α ≃ β :=
  let a := Fintype.equivFin γ
  sumRemoveFin _ ((Equiv.sumCongr (Equiv.refl α) a.symm).trans
    (e.trans (Equiv.sumCongr (Equiv.refl β) a)))

abbrev PosPart {α : Type} (s : α → ℤ) := {a : α // s a = 1}
abbrev NegPart {α : Type} (s : α → ℤ) := {a : α // s a = -1}

noncomputable def posTransport {α β : Type} {s : α → ℤ} {t : β → ℤ}
    (e : α ≃ β) (he : ∀ a, t (e a) = s a) : PosPart s ≃ PosPart t :=
  Equiv.subtypeEquiv e (fun a => by rw [he])

noncomputable def negTransport {α β : Type} {s : α → ℤ} {t : β → ℤ}
    (e : α ≃ β) (he : ∀ a, t (e a) = s a) : NegPart s ≃ NegPart t :=
  Equiv.subtypeEquiv e (fun a => by rw [he])

/-- Split by the fixed-record predicate, keeping the original data. -/
noncomputable def splitPart {α : Type} (s : α → ℤ) (p : α → Prop) (v : ℤ) :
    {a : α // s a = v ∧ p a} ⊕ {a : α // s a = v ∧ ¬p a} ≃ {a : α // s a = v} := by
  classical
  let fixed : {a : α // s a = v ∧ p a} ≃ {a : {a : α // s a = v} // p a.val} :=
    { toFun := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
      invFun := fun a => ⟨a.val.val,a.val.property,a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let moving : {a : α // s a = v ∧ ¬p a} ≃ {a : {a : α // s a = v} // ¬p a.val} :=
    { toFun := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
      invFun := fun a => ⟨a.val.val,a.val.property,a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sumCongr fixed moving).trans (Equiv.sumCompl _)

/-- Restrict a sign-reversing toggle to the two disjoint moving parts. -/
def movingEquiv {α : Type} (s : α → ℤ) (p : α → Prop) (f : α → α)
    (hf : Function.Involutive f) (hp : ∀ a, p (f a) ↔ p a)
    (hs : ∀ a, ¬p a → s a + s (f a) = 0) :
    {a : α // s a = -1 ∧ ¬p a} ≃ {a : α // s a = 1 ∧ ¬p a} where
  toFun a := ⟨f a.val, by have := hs a.val a.property.2; have := a.property.1; omega,
    mt (hp a.val).mp a.property.2⟩
  invFun a := ⟨f a.val, by have := hs a.val a.property.2; have := a.property.1; omega,
    mt (hp a.val).mp a.property.2⟩
  left_inv a := Subtype.ext (hf a.val)
  right_inv a := Subtype.ext (hf a.val)

/-- Pair all moving negative records with moving positive records, then use
the specified unsigned pairing on the fixed records. -/
noncomputable def matchedParts {α A : Type} (s : α → ℤ) (p : α → Prop) (f : α → α)
    (hf : Function.Involutive f) (hp : ∀ a, p (f a) ↔ p a)
    (hs : ∀ a, ¬p a → s a + s (f a) = 0)
    (e : A ⊕ {a : α // s a = -1 ∧ p a} ≃ {a : α // s a = 1 ∧ p a}) :
    A ⊕ NegPart s ≃ PosPart s :=
  (Equiv.sumCongr (Equiv.refl A) (splitPart s p (-1)).symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr e (movingEquiv s p f hf hp hs)).trans (splitPart s p 1)))

variable {N K j L : ℕ} [NeZero N]

/-- Restricted marked words and the negative choice labels give all positive
choice labels, by toggling the least available coordinate on the moving part. -/
noncomputable def choiceMatched (R : Finset Bool) :
    (RestrictedWord N K j L R × Fin N) ⊕
      NegPart (fun a : ChoiceFamily N K j L R => sign a.2.val) ≃
        PosPart (fun a : ChoiceFamily N K j L R => sign a.2.val) := by
  classical
  let s := fun a : ChoiceFamily N K j L R => sign a.2.val
  let p := fun a : ChoiceFamily N K j L R => available a.1.1.val R = ∅
  have hs (a : ChoiceFamily N K j L R) (ha : p a) : s a = 1 := by
    have he : a.2.val = ∅ := subset_empty.mp ((mem_powerset.mp a.2.property).trans (le_of_eq ha))
    simp [s,he,sign]
  letI : IsEmpty {a : ChoiceFamily N K j L R // s a = -1 ∧ p a} :=
    ⟨fun a => by have := hs a.val a.property.2; have := a.property.1; omega⟩
  let e : {a : ChoiceFamily N K j L R // p a} ≃
      {a : ChoiceFamily N K j L R // s a = 1 ∧ p a} :=
    { toFun := fun a => ⟨a.val,hs a.val a.property,a.property⟩
      invFun := fun a => ⟨a.val,a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact matchedParts s p (cancelChoice R) (cancelChoice_involutive R)
    (fun _ => Iff.rfl) (fun a ha => cancelChoice_sign R a (nonempty_iff_ne_empty.mpr ha))
    ((Equiv.sumEmpty _ _).trans ((survivorsEquiv R).trans e))

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
