/- GID: D5/S3/Combinatorics/Permutation/WachsWeakOrder/WeakLength
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/WachsWeakOrder/WeakLength
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Position inversion inclusion and the type-A Coxeter length criterion. -/

import D5.S3.Combinatorics.Permutation.WachsWeakOrder.Blocks
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.WachsWeakOrder

open Classical in
noncomputable def inversions {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => Inv w p.1 p.2)

@[simp] theorem mem_inversions {n : ℕ} {w : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ inversions w ↔ Inv w p.1 p.2 := by
  simp [inversions]

/-- The length of a permutation in the inversion-count convention. -/
noncomputable def inversionLength {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (inversions w).card

/-- The inversion count of `v ∘ u⁻¹` counts each pair whose relative
value order differs between the two inputs. -/
theorem inversionLength_comp_symm {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    inversionLength ((v * u⁻¹)) =
      (inversions v \ inversions u).card + (inversions u \ inversions v).card := by
  classical
  let s := inversions v \ inversions u
  let t := inversions u \ inversions v
  have hdisj : Disjoint s t := Finset.disjoint_left.mpr fun _ hs ht =>
    (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp ht).1
  rw [inversionLength, ← Finset.card_union_of_disjoint hdisj]
  let forward (p : Fin n × Fin n) :=
    if u.symm p.1 < u.symm p.2 then (u.symm p.1, u.symm p.2) else (u.symm p.2, u.symm p.1)
  let backward (p : Fin n × Fin n) :=
    if u p.1 < u p.2 then (u p.1, u p.2) else (u p.2, u p.1)
  refine Finset.card_nbij' forward backward ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    have hi : a < b ∧ v (u.symm b) < v (u.symm a) := mem_inversions.mp h
    change forward (a, b) ∈ s ∪ t
    by_cases hl : u.symm a < u.symm b
    · have hforward : forward (a,b) = (u.symm a,u.symm b) := by simp [forward, hl]
      rw [hforward]
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_inversions.mpr ⟨hl, hi.2⟩, fun H => ?_⟩
      have H' := (mem_inversions.mp H).2
      exact hi.1.not_gt (by simpa only [u.apply_symm_apply] using H')
    · have hg : u.symm b < u.symm a :=
        lt_of_le_of_ne (le_of_not_gt hl) fun H => hi.1.ne (u.symm.injective H).symm
      have hforward : forward (a,b) = (u.symm b,u.symm a) := by simp [forward, hl]
      rw [hforward]
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_inversions.mpr ⟨hg, ?_⟩, fun H => hi.2.not_gt (mem_inversions.mp H).2⟩
      change u (u.symm a) < u (u.symm b)
      simpa only [u.apply_symm_apply] using hi.1
  · rintro ⟨i,j⟩ h
    change (i,j) ∈ s ∪ t at h
    change backward (i,j) ∈ inversions ((v * u⁻¹))
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨hv, hu⟩ := Finset.mem_sdiff.mp h
      have hi : Inv v i j := mem_inversions.mp hv
      have hl : u i < u j := lt_of_le_of_ne
        (le_of_not_gt fun H => hu (mem_inversions.mpr ⟨hi.1, H⟩))
        (fun H => hi.1.ne (u.injective H))
      rw [show backward (i,j) = (u i, u j) by simp [backward, hl]]
      apply mem_inversions.mpr
      change u i < u j ∧ v (u.symm (u j)) < v (u.symm (u i))
      simpa only [u.symm_apply_apply] using And.intro hl hi.2
    · obtain ⟨hu, hv⟩ := Finset.mem_sdiff.mp h
      have hi : Inv u i j := mem_inversions.mp hu
      have hl : v i < v j := lt_of_le_of_ne
        (le_of_not_gt fun H => hv (mem_inversions.mpr ⟨hi.1, H⟩))
        (fun H => hi.1.ne (v.injective H))
      rw [show backward (i,j) = (u j, u i) by simp [backward, hi.2.not_gt]]
      apply mem_inversions.mpr
      change u j < u i ∧ v (u.symm (u i)) < v (u.symm (u j))
      simpa only [u.symm_apply_apply] using And.intro hi.2 hl
  · rintro ⟨a,b⟩ h
    have hab := (mem_inversions.mp h).1
    change a < b at hab
    change backward (forward (a,b)) = (a,b)
    by_cases hl : u.symm a < u.symm b
    · simp [forward, backward, hl, hab]
    · simp [forward, backward, hl, hab.not_gt]
  · rintro ⟨i,j⟩ h
    change (i,j) ∈ s ∪ t at h
    have hij : i < j := (Finset.mem_union.mp h).elim
      (fun H => (mem_inversions.mp (Finset.mem_sdiff.mp H).1).1)
      (fun H => (mem_inversions.mp (Finset.mem_sdiff.mp H).1).1)
    change forward (backward (i,j)) = (i,j)
    by_cases hl : u i < u j
    · simp [forward, backward, hl, hij]
    · simp [forward, backward, hl, hij.not_gt]

theorem leftWeakLE_iff_subset {n : ℕ} {u v : Equiv.Perm (Fin n)} :
    LeftWeakLE u v ↔ inversions u ⊆ inversions v := by
  refine ⟨fun h p hp => mem_inversions.mpr (h (mem_inversions.mp hp)), ?_⟩
  exact fun h i j hi => mem_inversions.mp (h (x := (i,j)) (mem_inversions.mpr hi))

/-- Inclusion of position inversion sets is the left weak length comparison. -/
theorem leftWeakLE_iff_length {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    LeftWeakLE u v ↔
      inversionLength ((v * u⁻¹)) + inversionLength u = inversionLength v := by
  classical
  rw [leftWeakLE_iff_subset, inversionLength_comp_symm]
  unfold inversionLength
  have hu := Finset.card_sdiff_add_card_inter (inversions v) (inversions u)
  have hv := Finset.card_sdiff_add_card_inter (inversions u) (inversions v)
  rw [Finset.inter_comm (inversions v) (inversions u)] at hu
  constructor
  · intro h
    have hzero : (inversions u \ inversions v).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr h)
    omega
  · intro h
    apply Finset.sdiff_eq_empty_iff_subset.mp
    apply Finset.card_eq_zero.mp
    omega

end D5.S3.Combinatorics.Permutation.WachsWeakOrder
