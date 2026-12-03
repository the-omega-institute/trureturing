/- GID: D5/S3/Combinatorics/Permutation/WachsWeakOrder/Join
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/WachsWeakOrder/Join
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Construction of joins in the induced odd Wachs order. -/

import D5.S3.Combinatorics.Permutation.WachsWeakOrder.BlockClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.WachsWeakOrder

open Relation

variable {m : ℕ}

/-- A two-position block descends exactly when an input inverts its positions. -/
private def descends (u v : Perm m) (r : Pos m) (a : Block m) : Prop :=
  ∃ j, blockOf r j = a ∧ UnionInv u v (blockHead r a) j

private theorem UnionInv.lt {u v : Perm m} {i j : Pos m} (h : UnionInv u v i j) : i < j :=
  h.elim And.left And.left

open Classical in
private noncomputable def bit (u v : Perm m) (r i : Pos m) : ℕ :=
  if blockOf r i = blockOf r r then 0
  else if (i = blockHead r (blockOf r i) ↔ descends u v r (blockOf r i)) then 1 else 0

private theorem bit_le_one (u v : Perm m) (r i : Pos m) : bit u v r i ≤ 1 := by
  unfold bit
  split
  · omega
  split <;> omega

open Classical in
private theorem bit_values {u v : Perm m} {r i j : Pos m}
    (hr : r.val % 2 = 0) (hij : i < j) (he : blockOf r i = blockOf r j) :
    if UnionInv u v i j
      then bit u v r i = 1 ∧ bit u v r j = 0
      else bit u v r i = 0 ∧ bit u v r j = 1 := by
  classical
  have ⟨hi, _⟩ := blockOf_ordered_pair hr hij he
  have hnj : j ≠ blockHead r (blockOf r j) := by rw [← he, ← hi]; exact ne_of_gt hij
  have hnr : blockOf r i ≠ blockOf r r := by
    intro h
    have h₁ := (blockOf_eq_singleton hr).mp h
    have h₂ := (blockOf_eq_singleton hr).mp (he.symm.trans h)
    exact (ne_of_lt hij) (h₁.trans h₂.symm)
  have hd : descends u v r (blockOf r i) ↔ UnionInv u v i j := by
    constructor
    · rintro ⟨k, hk, h⟩
      rw [← hi] at h
      have hjv := (blockOf_ordered_pair hr hij he).2
      have hkv := (blockOf_ordered_pair hr h.lt hk.symm).2
      exact (show k = j from Fin.ext (hkv.trans hjv.symm)) ▸ h
    · exact fun h => ⟨j, he.symm, hi ▸ h⟩
  have hnrj : blockOf r j ≠ blockOf r r := he.symm ▸ hnr
  by_cases h : UnionInv u v i j
  · have hdi := hd.mpr h
    have hdj : descends u v r (blockOf r j) := he ▸ hdi
    have hbi : i = blockHead r (blockOf r i) ↔ descends u v r (blockOf r i) :=
      ⟨fun _ => hdi, fun _ => hi⟩
    have hbj : ¬ (j = blockHead r (blockOf r j) ↔ descends u v r (blockOf r j)) :=
      fun H => hnj (H.mpr hdj)
    rw [ite_eq_left h]
    unfold bit
    rw [ite_eq_right hnr, ite_eq_right hnrj, ite_eq_left hbi, ite_eq_right hbj]
    exact ⟨rfl, rfl⟩
  · have hdi := mt hd.mp h
    have hdj : ¬ descends u v r (blockOf r j) := he ▸ hdi
    have hbi : ¬ (i = blockHead r (blockOf r i) ↔ descends u v r (blockOf r i)) :=
      fun H => hdi (H.mp hi)
    have hbj : j = blockHead r (blockOf r j) ↔ descends u v r (blockOf r j) :=
      ⟨fun H => (hnj H).elim, fun H => (hdj H).elim⟩
    rw [ite_eq_right h]
    unfold bit
    rw [ite_eq_right hnr, ite_eq_right hnrj, ite_eq_right hbi, ite_eq_left hbj]
    exact ⟨rfl, rfl⟩

private noncomputable def expanded (u v : Perm m) (r : Pos m) (ρ : Equiv.Perm (Block m))
    (hρ : ρ (blockOf r r) = Fin.last m) (i : Pos m) : Pos m :=
  ⟨2 * (ρ (blockOf r i)).val + bit u v r i, by
    by_cases h : blockOf r i = blockOf r r
    · simp [bit, h, hρ]
    · have hlt : ρ (blockOf r i) < Fin.last m :=
        lt_of_le_of_ne (Fin.le_last _) fun H => h (ρ.injective (H.trans hρ.symm))
      have hv : (ρ (blockOf r i)).val < m := hlt
      have hb := bit_le_one u v r i
      omega⟩

private theorem expanded_val (u v : Perm m) (r : Pos m) (ρ : Equiv.Perm (Block m))
    (hρ : ρ (blockOf r r) = Fin.last m) (i : Pos m) :
    (expanded u v r ρ hρ i).val = 2 * (ρ (blockOf r i)).val + bit u v r i := rfl

private theorem expanded_injective {u v : Perm m} {r : Pos m} {ρ : Equiv.Perm (Block m)}
    (hr : r.val % 2 = 0) (hρ : ρ (blockOf r r) = Fin.last m) :
    Function.Injective (expanded u v r ρ hρ) := by
  intro i j he
  have hv := congrArg Fin.val he
  rw [expanded_val, expanded_val] at hv
  have hi := bit_le_one u v r i
  have hj := bit_le_one u v r j
  have hblock : blockOf r i = blockOf r j := ρ.injective (Fin.ext (by omega))
  have hbit : bit u v r i = bit u v r j := by omega
  by_contra hne
  have finish {x y : Pos m} (hxy : x < y) (hb : blockOf r x = blockOf r y)
      (hbit : bit u v r x = bit u v r y) : False := by
    have H := bit_values (u := u) (v := v) hr hxy hb
    split at H <;> omega
  exact (lt_or_gt_of_ne hne).elim (fun h => finish h hblock hbit)
    (fun h => finish h hblock.symm hbit.symm)

private noncomputable def expandPerm (u v : Perm m) (r : Pos m) (ρ : Equiv.Perm (Block m))
    (hr : r.val % 2 = 0) (hρ : ρ (blockOf r r) = Fin.last m) : Perm m :=
  Equiv.ofBijective (expanded u v r ρ hρ) (expanded_injective hr hρ).bijective_of_finite

private theorem expandPerm_apply_val (u v : Perm m) (r : Pos m) (ρ : Equiv.Perm (Block m))
    (hr : r.val % 2 = 0) (hρ : ρ (blockOf r r) = Fin.last m) (i : Pos m) :
    (expandPerm u v r ρ hr hρ i).val = 2 * (ρ (blockOf r i)).val + bit u v r i := rfl

private theorem expandPerm_singleton (u v : Perm m) (r : Pos m) (ρ : Equiv.Perm (Block m))
    (hr : r.val % 2 = 0) (hρ : ρ (blockOf r r) = Fin.last m) :
    singleton (expandPerm u v r ρ hr hρ) = r := by
  apply (expandPerm u v r ρ hr hρ).injective
  rw [apply_singleton]
  apply Fin.ext
  rw [expandPerm_apply_val, hρ]
  simp [bit, last]

private theorem expandPerm_isWachs (u v : Perm m) (r : Pos m) (ρ : Equiv.Perm (Block m))
    (hr : r.val % 2 = 0) (hρ : ρ (blockOf r r) = Fin.last m) :
    IsWachs (expandPerm u v r ρ hr hρ) := by
  classical
  let h := expandPerm u v r ρ hr hρ
  apply (isWachs_iff_blocks h).mpr
  change (singleton (expandPerm u v r ρ hr hρ)).val % 2 = 0 ∧ _
  rw [expandPerm_singleton]
  refine ⟨hr, fun i hi => ?_⟩
  have hir : i ≠ r := by
    rcases hi with ⟨H, _⟩ | ⟨H, _⟩
    · exact ne_of_lt H
    · exact ne_of_gt H
  have hiv : i.val + 1 < 2 * m + 1 := by
    rcases hi with ⟨H, _⟩ | ⟨H, hodd⟩
    · have H' : i.val < r.val := H
      have := r.isLt
      omega
    · have := i.isLt
      omega
  let j : Pos m := ⟨i.val + 1, hiv⟩
  have hjv : j.val = i.val + 1 := rfl
  have he := pairStart_blockOf_eq hi hjv hr
  have hne : ρ (blockOf r i) ≠ Fin.last m := fun H =>
    hir ((blockOf_eq_singleton hr).mp (ρ.injective (H.trans hρ.symm)))
  have hlt : (ρ (blockOf r i)).val < m :=
    show ρ (blockOf r i) < Fin.last m from lt_of_le_of_ne (Fin.le_last _) hne
  have hvi : (h i).val = 2 * (ρ (blockOf r i)).val + bit u v r i := rfl
  have hvj : (h j).val = 2 * (ρ (blockOf r i)).val + bit u v r j :=
    he.symm ▸ (expandPerm_apply_val u v r ρ hr hρ j)
  have hbit := bit_le_one u v r i
  have hn : h i ≠ last m := fun eq => by
    have H : (h i).val = 2 * m := congrArg Fin.val eq
    omega
  refine ⟨j, hjv, hn, ?_⟩
  apply Fin.ext
  have hb := bit_values (u := u) (v := v) hr (show i.val < j.val by omega) he
  unfold mate
  rw [dite_eq_right hn]
  split at hb
  · have ho : (h i).val % 2 ≠ 0 := by omega
    rw [ite_eq_right ho]
    change (h i).val - 1 = (h j).val
    omega
  · have heven : (h i).val % 2 = 0 := by omega
    rw [ite_eq_left heven]
    change (h i).val + 1 = (h j).val
    omega

private theorem expandPerm_inv_iff {u v : Perm m} {r : Pos m} {ρ : Equiv.Perm (Block m)}
    (hr : r.val % 2 = 0) (hρ : ρ (blockOf r r) = Fin.last m)
    {i j : Pos m} (hij : i < j) :
    Inv (expandPerm u v r ρ hr hρ) i j ↔
      (blockOf r i = blockOf r j ∧ UnionInv u v i j) ∨ ρ (blockOf r j) < ρ (blockOf r i) := by
  unfold Inv
  rw [and_iff_right hij]
  change (expandPerm u v r ρ hr hρ j).val < (expandPerm u v r ρ hr hρ i).val ↔ _
  rw [expandPerm_apply_val, expandPerm_apply_val]
  have hi := bit_le_one u v r i
  have hj := bit_le_one u v r j
  by_cases he : blockOf r i = blockOf r j
  · have hb := bit_values (u := u) (v := v) hr hij he
    rw [he, eq_self, true_and, lt_self_iff_false, or_false]
    split at hb
    · rename_i hh
      refine ⟨fun _ => hh, fun _ => ?_⟩
      rw [hb.1, hb.2]
      exact Nat.add_lt_add_left (by decide : 0 < 1) _
    · rename_i hh
      refine ⟨fun H => (False.elim ?_), fun H => (hh H).elim⟩
      rw [hb.1, hb.2] at H
      exact (Nat.not_lt_of_ge (Nat.add_le_add_left (by decide : 0 ≤ 1) _)) H
  · have hn : (ρ (blockOf r j)).val ≠ (ρ (blockOf r i)).val :=
      fun H => he (ρ.injective (Fin.ext H.symm))
    simp only [he, false_and, false_or]
    change _ ↔ (ρ (blockOf r j)).val < (ρ (blockOf r i)).val
    omega

/-- The join has its singleton at the last common odd record. -/
theorem exists_leftWeak_join_at_record (u v : Perm m) (hu : IsWachs u) (hv : IsWachs v)
    {r : Pos m} (hr : CommonOddRecord u v r)
    (hmax : ∀ ⦃j⦄, CommonOddRecord u v j → j ≤ r) :
    ∃ h : Perm m, singleton h = r ∧ IsWachs h ∧ LeftWeakLE u h ∧ LeftWeakLE v h ∧
      ∀ w : Perm m, IsWachs w → LeftWeakLE u w → LeftWeakLE v w → LeftWeakLE h w := by
  obtain ⟨ρ, hρ, ht⟩ := exists_rank_blockClosure hr
  have upper {i j : Pos m} (hinv : UnionInv u v i j) :
      Inv (expandPerm u v r ρ hr.1 ht) i j := by
    refine (expandPerm_inv_iff hr.1 ht hinv.lt).mpr ?_
    have hle := blockOf_mono r hinv.lt.le
    rcases lt_or_eq_of_le hle with hlt | he
    · exact Or.inr ((hρ hlt).mpr (.single ⟨hlt, Or.inr ⟨i, j, rfl, rfl, hinv⟩⟩))
    · exact Or.inl ⟨he, hinv⟩
  refine ⟨_, expandPerm_singleton u v r ρ hr.1 ht, expandPerm_isWachs u v r ρ hr.1 ht,
    fun _ _ h => upper (.inl h), fun _ _ h => upper (.inr h), ?_⟩
  intro w hw huw hvw i j hij
  obtain ⟨hsw, hsuffix⟩ := last_common_odd_record_forces hu hv hw huw hvw hr hmax
  rcases (expandPerm_inv_iff hr.1 ht hij.1).mp hij with ⟨_, h⟩ | h
  · exact h.elim (fun H => huw H) (fun H => hvw H)
  have hne : blockOf r i ≠ blockOf r j := fun H => (lt_irrefl _ (H ▸ h))
  have hlt := lt_of_le_of_ne (blockOf_mono r hij.1.le) hne
  exact blockClosure_forced hr hw hsw hsuffix hu hv huw hvw ((hρ hlt).mp h) rfl rfl

/-- Least upper bound of arbitrary odd-size Wachs permutations under inclusion
of their position inversion sets. -/
theorem exists_leftWeak_join (u v : Perm m) (hu : IsWachs u) (hv : IsWachs v) :
    ∃ h : Perm m, IsWachs h ∧ LeftWeakLE u h ∧ LeftWeakLE v h ∧
      ∀ w : Perm m, IsWachs w → LeftWeakLE u w → LeftWeakLE v w → LeftWeakLE h w := by
  obtain ⟨r, hr, hmax⟩ := exists_last_common_odd_record u v
  obtain ⟨h, _, hjoin⟩ := exists_leftWeak_join_at_record u v hu hv hr hmax
  exact ⟨h, hjoin⟩

end D5.S3.Combinatorics.Permutation.WachsWeakOrder
