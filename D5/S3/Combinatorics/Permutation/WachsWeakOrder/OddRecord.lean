/- GID: D5/S3/Combinatorics/Permutation/WachsWeakOrder/OddRecord
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/WachsWeakOrder/OddRecord
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The last common odd record constrains every Wachs upper bound. -/

import D5.S3.Combinatorics.Permutation.WachsWeakOrder.Blocks
import Mathlib.Data.Fintype.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.WachsWeakOrder

variable {m : ℕ}

/-- A common record at an odd position in the paper's one-based numbering. -/
def CommonOddRecord (u v : Perm m) (r : Pos m) : Prop :=
  r.val % 2 = 0 ∧ ∀ ⦃i⦄, i < r → u i < u r ∧ v i < v r

theorem exists_last_common_odd_record (u v : Perm m) :
    ∃ r, CommonOddRecord u v r ∧ ∀ ⦃j⦄, CommonOddRecord u v j → j ≤ r := by
  classical
  let records := Finset.univ.filter (CommonOddRecord u v)
  have hn : records.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, rfl, fun _ hi => (not_lt_of_ge (Fin.zero_le _) hi).elim⟩⟩
  refine ⟨records.max' hn, (Finset.mem_filter.mp (Finset.max'_mem records hn)).2, ?_⟩
  exact fun _ hj => records.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

theorem CommonOddRecord.le_singletons {u v : Perm m} {r : Pos m}
    (hr : CommonOddRecord u v r) : r ≤ singleton u ∧ r ≤ singleton v := by
  constructor
  · exact le_of_not_gt fun h =>
      (not_lt_of_gt (lt_apply_singleton u (ne_of_gt h))) (hr.2 h).1
  · exact le_of_not_gt fun h =>
      (not_lt_of_gt (lt_apply_singleton v (ne_of_gt h))) (hr.2 h).2

private theorem inv_into_of_not_record {u v : Perm m} {j : Pos m}
    (he : j.val % 2 = 0) (hn : ¬ CommonOddRecord u v j) :
    ∃ i, Inv u i j ∨ Inv v i j := by
  classical
  by_contra! h
  refine hn ⟨he, fun i hij => ?_⟩
  obtain ⟨hu, hv⟩ := h i
  exact ⟨lt_of_le_of_ne (le_of_not_gt fun H => hu ⟨hij, H⟩)
      (fun H => ne_of_lt hij (u.injective H)),
    lt_of_le_of_ne (le_of_not_gt fun H => hv ⟨hij, H⟩)
      (fun H => ne_of_lt hij (v.injective H))⟩

/-- Extend an inversion into an even pair start before the input singleton,
and move its lower endpoint to the record or retain a predecessor beyond it. -/
private theorem record_step {z : Perm m} (hz : IsWachs z) {r i j k : Pos m}
    (hrec : ∀ ⦃a⦄, a < r → z a < z r) (he : r.val % 2 = 0)
    (hrj : r.val + 2 ≤ j.val) (hj : j.val % 2 = 0) (hjs : j ≤ singleton z)
    (hik : Inv z i j) (hjk : k = j ∨ k.val = j.val + 1) :
    Inv z r k ∨ (r.val + 2 ≤ i.val ∧ Inv z i k) := by
  have hij : i.val < j.val := hik.1
  have hjk' : j.val ≤ k.val := by rcases hjk with rfl | h <;> omega
  have hjs' : j < singleton z := lt_of_le_of_ne hjs fun h => by
    have hs := lt_apply_singleton z (ne_of_lt (h ▸ hik.1))
    exact (not_lt_of_gt hs) (h ▸ hik.2)
  have hik' : Inv z i k := by
    rcases hjk with rfl | hk
    · exact hik
    · have hp := valuePair_of_start hz (.inl ⟨hjs', hj⟩) hk
      have hne : i ≠ k := ne_of_lt (show i.val < k.val by omega)
      exact ⟨show i.val < k.val by omega, (hp.lt_iff (ne_of_lt hik.1) hne).mp hik.2⟩
  have hrk : r < k := show r.val < k.val by omega
  by_cases hri : r.val + 2 ≤ i.val
  · exact Or.inr ⟨hri, hik'⟩
  left
  refine ⟨hrk, ?_⟩
  rcases lt_trichotomy i r with h | rfl | h
  · exact hik'.2.trans (hrec h)
  · exact hik'.2
  · have h' : r.val < i.val := h
    have hrs : r < singleton z := (show r < j from show r.val < j.val by omega).trans hjs'
    have hp := valuePair_of_start hz (.inl ⟨hrs, he⟩) (show i.val = r.val + 1 by omega)
    exact (hp.gt_iff (ne_of_gt hrk) (ne_of_gt hik'.1)).mpr hik'.2

/-- Any Wachs common upper bound has its singleton at or before the last common
odd record, and inverts every position strictly after that record. -/
theorem last_common_odd_record_forces {u v w : Perm m}
    (hu : IsWachs u) (hv : IsWachs v) (hw : IsWachs w)
    (huw : LeftWeakLE u w) (hvw : LeftWeakLE v w)
    {r : Pos m} (hr : CommonOddRecord u v r)
    (hmax : ∀ ⦃j⦄, CommonOddRecord u v j → j ≤ r) :
    singleton w ≤ r ∧ ∀ ⦃k⦄, r < k → Inv w r k := by
  have hsw : singleton w ≤ r := by
    apply hmax
    refine ⟨singleton_even hw, fun i hi => ?_⟩
    have hwi := lt_apply_singleton w (ne_of_lt hi)
    exact ⟨lt_of_le_of_ne (le_of_not_gt fun H => (not_lt_of_gt hwi) (huw ⟨hi, H⟩).2)
        (fun H => ne_of_lt hi (u.injective H)),
      lt_of_le_of_ne (le_of_not_gt fun H => (not_lt_of_gt hwi) (hvw ⟨hi, H⟩).2)
        (fun H => ne_of_lt hi (v.injective H))⟩
  refine ⟨hsw, ?_⟩
  let p := min (singleton u) (singleton v)
  have hpu : p ≤ singleton u := min_le_left ..
  have hpv : p ≤ singleton v := min_le_right ..
  have hrp : r ≤ p := le_min hr.le_singletons.1 hr.le_singletons.2
  have hpe : p.val % 2 = 0 := by
    rcases le_total (singleton u) (singleton v) with h | h
    · simpa only [p, min_eq_left h] using singleton_even hu
    · simpa only [p, min_eq_right h] using singleton_even hv
  have hp_inv {k : Pos m} (hpk : p < k) : Inv w p k := by
    rcases le_total (singleton u) (singleton v) with h | h
    · have heq : p = singleton u := min_eq_left h
      exact huw ⟨hpk, lt_apply_singleton u (heq ▸ ne_of_gt hpk) |>.trans_eq
        (congrArg u heq.symm)⟩
    · have heq : p = singleton v := min_eq_right h
      exact hvw ⟨hpk, lt_apply_singleton v (heq ▸ ne_of_gt hpk) |>.trans_eq
        (congrArg v heq.symm)⟩
  by_cases heq : r = p
  · exact heq ▸ @hp_inv
  have hrp₂ : r.val + 2 ≤ p.val := by
    have hle : r.val ≤ p.val := hrp
    have hne : r.val ≠ p.val := fun h => heq (Fin.ext h)
    have he := hr.1
    omega
  have suffix_two (n : ℕ) : ∀ k : Pos m, k.val = n → r.val + 2 ≤ k.val → Inv w r k := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k hkn hrk
      by_cases hpk : p < k
      · have hrp' := ih p.val (show p.val < n from hkn ▸ hpk) p rfl hrp₂
        exact ⟨hrp'.1.trans hpk, (hp_inv hpk).2.trans hrp'.2⟩
      have hkp : k.val ≤ p.val := le_of_not_gt hpk
      let j : Pos m := ⟨k.val - k.val % 2, by have := k.isLt; omega⟩
      have hj_val : j.val = k.val - k.val % 2 := rfl
      have hje : j.val % 2 = 0 := by omega
      have hrj : r.val + 2 ≤ j.val := by have := hr.1; omega
      have hjp : j ≤ p := show j.val ≤ p.val by omega
      have hjk : k = j ∨ k.val = j.val + 1 := by
        by_cases h : k.val % 2 = 0
        · exact Or.inl (Fin.ext (by omega))
        · exact Or.inr (by omega)
      obtain ⟨i, hi⟩ := inv_into_of_not_record hje
        (fun h => (show ¬ j ≤ r from show ¬ j.val ≤ r.val by omega) (hmax h))
      have finish {z : Perm m} (hz : IsWachs z) (hzw : LeftWeakLE z w)
          (hrec : ∀ ⦃a⦄, a < r → z a < z r) (hjs : j ≤ singleton z)
          (hij : Inv z i j) : Inv w r k := by
        rcases record_step hz hrec hr.1 hrj hje hjs hij hjk with h | ⟨hri, h⟩
        · exact hzw h
        · have h' := hzw h
          have hir := ih i.val (show i.val < n from hkn ▸ h'.1) i rfl hri
          exact ⟨hir.1.trans h'.1, h'.2.trans hir.2⟩
      exact hi.elim (finish hu huw (fun _ h => (hr.2 h).1) (hjp.trans hpu))
        (finish hv hvw (fun _ h => (hr.2 h).2) (hjp.trans hpv))
  intro k hrk
  have hlt : r.val < k.val := hrk
  by_cases hk : r.val + 2 ≤ k.val
  · exact suffix_two k.val k rfl hk
  have hkval : k.val = r.val + 1 := by omega
  let l : Pos m := ⟨r.val + 2, by have := p.isLt; omega⟩
  have hl : l.val = r.val + 2 := rfl
  have hkl : l.val = k.val + 1 := by omega
  have hsk : singleton w < k := lt_of_le_of_lt hsw hrk
  have hke : k.val % 2 = 1 := by have := hr.1; omega
  have hpw := valuePair_of_start hw (.inr ⟨hsk, hke⟩) hkl
  have hrl := suffix_two l.val l rfl (by omega)
  exact ⟨hrk, (hpw.lt_iff (ne_of_lt hrk) (ne_of_lt hrl.1)).mpr hrl.2⟩

end D5.S3.Combinatorics.Permutation.WachsWeakOrder
