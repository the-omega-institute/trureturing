/- GID: D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Forced block inversions in Wachs common upper bounds. -/

import D5.S3.Combinatorics.Permutation.WachsWeakOrder.BlockIndex
import D5.S3.Combinatorics.Permutation.WachsWeakOrder.InversionClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.WachsWeakOrder

open Relation
open D5.S3.Combinatorics.Permutation.WachsWeakOrder.InversionClosure

variable {m : ℕ}

def UnionInv (u v : Perm m) (i j : Pos m) : Prop := Inv u i j ∨ Inv v i j

/-- Edges witnessed by an input inversion or leaving the singleton block. -/
def BlockEdge (u v : Perm m) (r : Pos m) (a b : Block m) : Prop :=
  a < b ∧ (a = blockOf r r ∨
    ∃ i j, blockOf r i = a ∧ blockOf r j = b ∧ UnionInv u v i j)

theorem blockEdge_coTransitive (u v : Perm m) (r : Pos m) (he : r.val % 2 = 0) :
    CoTransitive (BlockEdge u v r) := by
  intro a b c hab hbc hac
  rcases hac.2 with ht | ⟨i, j, hi, hj, hij⟩
  · exact Or.inl ⟨hab, Or.inl ht⟩
  let k := blockHead r b
  have hk : blockOf r k = b := blockOf_blockHead he b
  have hik : i < k := lt_of_blockOf_lt (hi.symm ▸ hk.symm ▸ hab)
  have hkj : k < j := lt_of_blockOf_lt (hk.symm ▸ hj.symm ▸ hbc)
  have split_inv (z : Perm m) (h : Inv z i j) : Inv z i k ∨ Inv z k j := by
    by_cases hz : z k < z i
    · exact Or.inl ⟨hik, hz⟩
    · exact Or.inr ⟨hkj, h.2.trans_le (le_of_not_gt hz)⟩
  rcases hij with hu | hv
  · rcases split_inv u hu with h | h
    · exact Or.inl ⟨hab, Or.inr ⟨i, k, hi, hk, Or.inl h⟩⟩
    · exact Or.inr ⟨hbc, Or.inr ⟨k, j, hk, hj, Or.inl h⟩⟩
  · rcases split_inv v hv with h | h
    · exact Or.inl ⟨hab, Or.inr ⟨i, k, hi, hk, Or.inr h⟩⟩
    · exact Or.inr ⟨hbc, Or.inr ⟨k, j, hk, hj, Or.inr h⟩⟩

theorem not_blockEdge_into_singleton {u v : Perm m} {r : Pos m}
    (hr : CommonOddRecord u v r) (a : Block m) : ¬ BlockEdge u v r a (blockOf r r) := by
  rintro ⟨hab, rfl | ⟨i, j, _, hj, hij⟩⟩
  · exact lt_irrefl _ hab
  have h := (blockOf_eq_singleton hr.1).mp hj
  subst j
  rcases hij with h | h
  · exact (not_lt_of_gt (hr.2 h.1).1) h.2
  · exact (not_lt_of_gt (hr.2 h.1).2) h.2

private theorem not_blockClosure_into_singleton {u v : Perm m} {r : Pos m}
    (hr : CommonOddRecord u v r) (a : Block m) :
    ¬ TransGen (BlockEdge u v r) a (blockOf r r) := by
  intro h
  cases h with
  | single h => exact not_blockEdge_into_singleton hr _ h
  | tail _ h => exact not_blockEdge_into_singleton hr _ h

/-- An edge forces all of its cross-block comparisons in every Wachs common
upper bound. Before the singleton the input pairs agree with the tiling.
After it the upper bound pairs agree with the tiling. -/
theorem blockEdge_forced {u v w : Perm m} {r : Pos m}
    (hr : CommonOddRecord u v r) (hw : IsWachs w)
    (hsw : singleton w ≤ r) (hsuffix : ∀ ⦃k⦄, r < k → Inv w r k)
    (hu : IsWachs u) (hv : IsWachs v) (huw : LeftWeakLE u w) (hvw : LeftWeakLE v w)
    {a b : Block m} (hab : BlockEdge u v r a b) {x y : Pos m}
    (hx : blockOf r x = a) (hy : blockOf r y = b) : Inv w x y := by
  have hxy : x < y := lt_of_blockOf_lt (hx.symm ▸ hy.symm ▸ hab.1)
  have hbt : b ≠ blockOf r r := fun H => not_blockEdge_into_singleton hr a (H ▸ hab)
  rcases hab.2 with ha | ⟨i, j, hi, hj, hij⟩
  · have he : x = r := (blockOf_eq_singleton hr.1).mp (hx.trans ha)
    exact he ▸ hsuffix (he ▸ hxy)
  have extend {z : Perm m} (hz : IsWachs z) (hzr : r ≤ singleton z)
      (hzw : LeftWeakLE z w) (hij : Inv z i j) : Inv w x y := by
    have hix : blockOf r i = blockOf r x := hi.trans hx.symm
    have hjy : blockOf r j = blockOf r y := hj.trans hy.symm
    have hxj : x < j := lt_of_blockOf_lt (hx.symm ▸ hj.symm ▸ hab.1)
    have hiy : i < y := lt_of_blockOf_lt (hi.symm ▸ hy.symm ▸ hab.1)
    have moveSource {z' : Perm m} {k : Pos m} (hik : i < k) (hxk : x < k)
        (hpair : i ≠ x → ValuePair z' i x) (h : z' k < z' i) : z' k < z' x := by
      by_cases e : i = x
      · simpa only [e] using h
      · exact ((hpair e).gt_iff (ne_of_gt hik) (ne_of_gt hxk)).mp h
    have moveTarget {z' : Perm m} {k : Pos m} (hkj : k < j) (hky : k < y)
        (hpair : j ≠ y → ValuePair z' j y) (h : z' j < z' k) : z' y < z' k := by
      by_cases e : j = y
      · simpa only [e] using h
      · exact ((hpair e).lt_iff (ne_of_lt hkj) (ne_of_lt hky)).mp h
    rcases lt_or_gt_of_ne hbt with hbl | hbr
    · have hal := hab.1.trans hbl
      have hsource := moveSource hij.1 hxj
        (valuePair_of_same_block_left hz hr.1 hzr (hi.symm ▸ hal) hix) hij.2
      have htarget := moveTarget hxj hxy
        (valuePair_of_same_block_left hz hr.1 hzr (hj.symm ▸ hbl) hjy) hsource
      exact hzw ⟨hxy, htarget⟩
    have htargetPair := valuePair_of_same_block_right hw hr.1 hsw (hj.symm ▸ hbr) hjy
    rcases lt_trichotomy a (blockOf r r) with hal | ha | har
    · have hsource := moveSource hij.1 hxj
        (valuePair_of_same_block_left hz hr.1 hzr (hi.symm ▸ hal) hix) hij.2
      exact ⟨hxy, moveTarget hxj hxy htargetPair (hzw ⟨hxj, hsource⟩).2⟩
    · have he : x = r := (blockOf_eq_singleton hr.1).mp (hx.trans ha)
      exact he ▸ hsuffix (he ▸ hxy)
    · have htarget := moveTarget hij.1 hiy htargetPair (hzw hij).2
      exact ⟨hxy, moveSource hiy hxy
        (valuePair_of_same_block_right hw hr.1 hsw (hi.symm ▸ har) hix) htarget⟩
  exact hij.elim (extend hu hr.le_singletons.1 huw) (extend hv hr.le_singletons.2 hvw)

theorem blockClosure_forced {u v w : Perm m} {r : Pos m} (hr : CommonOddRecord u v r)
    (hw : IsWachs w) (hsw : singleton w ≤ r) (hsuffix : ∀ ⦃k⦄, r < k → Inv w r k)
    (hu : IsWachs u) (hv : IsWachs v) (huw : LeftWeakLE u w) (hvw : LeftWeakLE v w)
    {a b : Block m} (hab : TransGen (BlockEdge u v r) a b) {x y : Pos m}
    (hx : blockOf r x = a) (hy : blockOf r y = b) : Inv w x y := by
  induction hab generalizing y with
  | single h => exact blockEdge_forced hr hw hsw hsuffix hu hv huw hvw h hx hy
  | @tail d b _ h ih =>
    have hmid := blockOf_blockHead hr.1 d
    have hleft := ih hmid
    have hright := blockEdge_forced hr hw hsw hsuffix hu hv huw hvw h hmid hy
    exact ⟨hleft.1.trans hright.1, hright.2.trans hleft.2⟩

theorem exists_rank_blockClosure {u v : Perm m} {r : Pos m} (hr : CommonOddRecord u v r) :
    ∃ ρ : Equiv.Perm (Block m),
      (∀ ⦃a b⦄, a < b → (ρ b < ρ a ↔ TransGen (BlockEdge u v r) a b)) ∧
      ρ (blockOf r r) = (Fin.last m) := by
  obtain ⟨ρ, hρ⟩ := exists_blockRanking (fun _ _ _ => TransGen.trans)
    (closure_coTransitive (blockEdge_coTransitive u v r hr.1))
  refine ⟨ρ, hρ, ?_⟩
  have ht : ∀ a, a ≠ blockOf r r → ρ a < ρ (blockOf r r) := by
    intro a ha
    rcases lt_or_gt_of_ne ha with h | h
    · have hn := not_blockClosure_into_singleton hr a
      exact lt_of_le_of_ne (le_of_not_gt fun H => hn ((hρ h).mp H))
        (fun H => ha (ρ.injective H))
    · exact (hρ h).mpr (.single ⟨h, Or.inl rfl⟩)
  by_contra h
  have ha : ρ.symm (Fin.last m) ≠ blockOf r r := fun e =>
    h ((congrArg ρ e).symm.trans (ρ.apply_symm_apply _))
  have hlast := ht _ ha
  rw [ρ.apply_symm_apply] at hlast
  exact (not_lt_of_ge (Fin.le_last _)) hlast

end D5.S3.Combinatorics.Permutation.WachsWeakOrder
