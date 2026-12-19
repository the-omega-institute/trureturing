/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramPartitionInsertion
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Distinguished-label insertion gives factorial-weight cancellation. -/

import D5.S3.Combinatorics.Partitions.SaganSundaramUpperIntervals
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Grade

/-! Inserting one distinguished label into an ordinary finite set partition. -/

open Finset
open scoped BigOperators

namespace SaganMobius
namespace Insertion

variable {α : Type*} [DecidableEq α] {s : Finset α} {a : α}

private theorem part_split (p : Finpartition s) {B : Finset α}
    (hB : B = ∅ ∨ B ∈ p.parts) :
    B ∪ (p.parts.erase B).sup id = s := by
  cases hB with
  | inl h =>
    subst B
    rw [empty_union, erase_eq_of_notMem (show ∅ ∉ p.parts from p.bot_notMem), p.sup_parts]
  | inr h =>
    have hp := p.sup_parts
    rw [← insert_erase h, sup_insert] at hp
    exact hp

private theorem disjoint_remainder (p : Finpartition s) {B : Finset α}
    (hB : B = ∅ ∨ B ∈ p.parts) :
    Disjoint B ((p.parts.erase B).sup id) := by
  cases hB with
  | inl h => subst B; exact disjoint_bot_left
  | inr h =>
    rw [disjoint_iff_inf_le]
    exact p.supIndep (erase_subset B p.parts) h (notMem_erase B p.parts) inf_le_left inf_le_right

/-- The empty choice inserts a singleton. A part choice inserts into that part. -/
def insertPart (ha : a ∉ s) (p : Finpartition s) (B : Finset α)
    (hB : B = ∅ ∨ B ∈ p.parts) : Finpartition (insert a s) where
  parts := insert (insert a B) (p.parts.erase B)
  supIndep := by
    apply (p.supIndep.subset (erase_subset B p.parts)).insert
    change Disjoint (insert a B) ((p.parts.erase B).sup id)
    rw [disjoint_insert_left]
    exact ⟨fun h => ha ((Finset.sup_le fun C hC => p.le (mem_of_mem_erase hC)) h),
      disjoint_remainder p hB⟩
  sup_parts := by
    rw [sup_insert]
    change insert a B ∪ (p.parts.erase B).sup id = insert a s
    rw [insert_union, part_split p hB]
  bot_notMem := by
    simp only [mem_insert, mem_erase, not_or]
    exact ⟨fun h => by simpa [← h] using (mem_insert_self a B), fun h => p.bot_notMem h.2⟩

private theorem insertPart_card (ha : a ∉ s) (p : Finpartition s) (B : Finset α)
    (hB : B = ∅ ∨ B ∈ p.parts) :
    (insertPart ha p B hB).parts.card = p.parts.card + if B = ∅ then 1 else 0 := by
  have hnew : insert a B ∉ p.parts := fun h => ha (p.le h (mem_insert_self a B))
  change (insert (insert a B) (p.parts.erase B)).card = _
  rw [card_insert_of_notMem (fun h => hnew (mem_of_mem_erase h))]
  rcases hB with rfl | hB
  · rw [erase_eq_of_notMem (show ∅ ∉ p.parts from p.bot_notMem)]
    simp
  · have hne : B ≠ ∅ := p.ne_bot hB
    have hp := card_pos.mpr ⟨B, hB⟩
    simp only [ite_eq_right hne, Nat.add_zero, card_erase_of_mem hB]
    omega

set_option maxHeartbeats 600000 in
/-- The removed label affects precisely one part. Empty intersections are discarded. -/
private theorem avoid_parts (q : Finpartition (insert a s)) {C : Finset α}
    (hC : C ∈ q.parts) (haC : a ∈ C) :
    (q.avoid {a}).parts = (insert (C.erase a) (q.parts.erase C)).erase ∅ := by
  have hother : ∀ D ∈ q.parts.erase C, a ∉ D := by
    intro D hD haD
    have h := mem_erase.mp hD
    exact (disjoint_left.mp (q.disjoint h.2 hC h.1)) haD haC
  ext D
  change D ∈ ((q.parts.image fun E => E \ {a}).erase ∅) ↔ _
  simp only [mem_erase, mem_image, mem_insert]
  constructor
  · rintro ⟨hne, E, hE, rfl⟩
    refine ⟨hne, ?_⟩
    by_cases heq : E = C
    · subst E
      exact Or.inl (sdiff_singleton_eq_erase a C)
    · have hEa := hother E (mem_erase.mpr ⟨heq, hE⟩)
      have hs : E \ {a} = E := by rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hEa]
      exact Or.inr (by simpa only [hs] using And.intro heq hE)
  · rintro ⟨hne, heq | hD⟩
    · exact ⟨hne, C, hC, (sdiff_singleton_eq_erase a C).trans heq.symm⟩
    · refine ⟨hne, D, hD.2, ?_⟩
      rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (hother D (mem_erase.mpr hD))]

private def eraseLabel (ha : a ∉ s) (q : Finpartition (insert a s)) : Finpartition s :=
  (q.avoid {a}).copy (by rw [sdiff_singleton_eq_erase, erase_insert ha])

private theorem eraseLabel_parts (ha : a ∉ s) (q : Finpartition (insert a s)) {C : Finset α}
    (hC : C ∈ q.parts) (haC : a ∈ C) :
    (eraseLabel ha q).parts = (insert (C.erase a) (q.parts.erase C)).erase ∅ :=
  avoid_parts q hC haC

private theorem eraseLabel_insertPart (ha : a ∉ s) (p : Finpartition s) (B : Finset α)
    (hB : B = ∅ ∨ B ∈ p.parts) :
    eraseLabel ha (insertPart ha p B hB) = p := by
  have hBsub : B ⊆ s := hB.elim (fun h => h ▸ empty_subset s) p.le
  have hnew : insert a B ∉ p.parts := fun h => ha (p.le h (mem_insert_self a B))
  apply Finpartition.ext
  rw [eraseLabel_parts ha _ (C := insert a B) (mem_insert_self _ _) (mem_insert_self _ _)]
  change (insert ((insert a B).erase a)
    ((insert (insert a B) (p.parts.erase B)).erase (insert a B))).erase ∅ = _
  rw [erase_insert (fun h => ha (hBsub h)), erase_insert (fun h => hnew (mem_of_mem_erase h))]
  rcases hB with rfl | hB
  · rw [erase_eq_of_notMem (show ∅ ∉ p.parts from p.bot_notMem), erase_insert (show ∅ ∉ p.parts from p.bot_notMem)]
  · rw [insert_erase hB, erase_eq_of_notMem (show ∅ ∉ p.parts from p.bot_notMem)]

private theorem insertPart_surjective (ha : a ∉ s) (q : Finpartition (insert a s)) :
    ∃ (B : Finset α) (hB : B = ∅ ∨ B ∈ (eraseLabel ha q).parts),
      insertPart ha (eraseLabel ha q) B hB = q := by
  obtain ⟨C, hC, haC⟩ := q.exists_mem (mem_insert_self a s)
  let B := C.erase a
  have hparts := eraseLabel_parts ha q hC haC
  have hB : B = ∅ ∨ B ∈ (eraseLabel ha q).parts := by
    by_cases hz : B = ∅
    · exact Or.inl hz
    · exact Or.inr (hparts ▸ mem_erase.mpr ⟨hz, mem_insert_self _ _⟩)
  have hnB : B ∉ q.parts.erase C := by
    intro h
    have hm := mem_erase.mp h
    have hne : B ≠ ⊥ := q.ne_bot hm.2
    exact hm.1 (q.disjoint.eq_of_le hm.2 hC hne (erase_subset _ _))
  have hn0 : (∅ : Finset α) ∉ q.parts.erase C := fun h => q.bot_notMem (mem_of_mem_erase h)
  refine ⟨B, hB, Finpartition.ext ?_⟩
  change insert (insert a B) ((eraseLabel ha q).parts.erase B) = q.parts
  change (eraseLabel ha q).parts = (insert B (q.parts.erase C)).erase ∅ at hparts
  rw [hparts, erase_right_comm, erase_insert hnB, erase_eq_of_notMem hn0, insert_erase haC, insert_erase hC]

private def choice (ha : a ∉ s) :
    (Σ p : Finpartition s, Option p.parts) → Finpartition (insert a s)
  | ⟨p, none⟩ => insertPart ha p ∅ (Or.inl rfl)
  | ⟨p, some B⟩ => insertPart ha p B.val (Or.inr B.property)

private theorem choice_bijective (ha : a ∉ s) : Function.Bijective (choice ha) := by
  constructor
  · rintro ⟨p, b⟩ ⟨q, c⟩ h
    have hp : eraseLabel ha (choice ha ⟨p, b⟩) = p := by
      cases b with
      | none => exact eraseLabel_insertPart ha p ∅ (Or.inl rfl)
      | some D => exact eraseLabel_insertPart ha p D.val (Or.inr D.property)
    have hq : eraseLabel ha (choice ha ⟨q, c⟩) = q := by
      cases c with
      | none => exact eraseLabel_insertPart ha q ∅ (Or.inl rfl)
      | some D => exact eraseLabel_insertPart ha q D.val (Or.inr D.property)
    have he : p = q := hp.symm.trans ((congrArg (eraseLabel ha) h).trans hq)
    subst q
    suffices bc : b = c by subst c; rfl
    let B := b.elim ∅ Subtype.val
    let C := c.elim ∅ Subtype.val
    have hrs : ∀ (z : Option p.parts), z.elim ∅ Subtype.val ⊆ s := by
      intro z
      cases z with
      | none => exact empty_subset _
      | some D => exact p.le D.property
    have hm : insert a B ∈ (choice ha ⟨p, b⟩).parts := by
      cases b <;> exact mem_insert_self _ _
    have hn : insert a C ∈ (choice ha ⟨p, c⟩).parts := by
      cases c <;> exact mem_insert_self _ _
    have hBC : insert a B = insert a C := by
      rw [h] at hm
      exact ((choice ha ⟨p, c⟩).part_eq_of_mem hm (mem_insert_self _ _)).symm.trans
        ((choice ha ⟨p, c⟩).part_eq_of_mem hn (mem_insert_self _ _))
    have hBC' : B = C := by
      have := congrArg (fun t : Finset α => t.erase a) hBC
      have hb : a ∉ B := fun h => ha (hrs b h)
      have hc : a ∉ C := fun h => ha (hrs c h)
      change (insert a B).erase a = (insert a C).erase a at this
      rwa [erase_insert hb, erase_insert hc] at this
    cases b with
    | none =>
      cases c with
      | none => rfl
      | some y => exact (p.ne_bot y.property hBC'.symm).elim
    | some x =>
      cases c with
      | none => exact (p.ne_bot x.property hBC').elim
      | some y => exact congrArg some (Subtype.ext hBC')
  · intro q
    obtain ⟨B, hB, hq⟩ := insertPart_surjective ha q
    rcases hB with h0 | hm
    · subst B
      exact ⟨⟨eraseLabel ha q, none⟩, hq⟩
    · exact ⟨⟨eraseLabel ha q, some ⟨B, hm⟩⟩, hq⟩

/-- Ordinary partitions split into a partition of the remaining labels and an insertion choice. -/
noncomputable def equiv (ha : a ∉ s) :
    (Σ p : Finpartition s, Option p.parts) ≃ Finpartition (insert a s) :=
  Equiv.ofBijective (choice ha) (choice_bijective ha)

@[simp] private theorem equiv_none_card (ha : a ∉ s) (p : Finpartition s) :
    ((equiv ha) ⟨p, none⟩).parts.card = p.parts.card + 1 := by
  exact insertPart_card ha p ∅ (Or.inl rfl)

@[simp] private theorem equiv_some_card (ha : a ∉ s) (p : Finpartition s) (B : p.parts) :
    ((equiv ha) ⟨p, some B⟩).parts.card = p.parts.card := by
  change (insertPart ha p B.val (Or.inr B.property)).parts.card = p.parts.card
  simpa only [ite_eq_right (show B.val ≠ ∅ from p.ne_bot B.property), Nat.add_zero] using
    insertPart_card ha p B.val (Or.inr B.property)

/-- Upper weight of an ordinary partition with the given number of blocks. -/
def weight (k : ℕ) : ℤ := (-1) ^ (k - 1) * (Nat.factorial (k - 1) : ℤ)

private theorem weight_cancel (r : ℕ) (hr : 0 < r) :
    weight (r + 1) + (r : ℤ) * weight r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  change (-1 : ℤ) ^ (k + 1 + 1 - 1) * (Nat.factorial (k + 1 + 1 - 1) : ℤ) +
    ((k + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (k + 1 - 1) * (Nat.factorial (k + 1 - 1) : ℤ)) = 0
  simp only [Nat.add_sub_cancel, Nat.factorial_succ k, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  ring

private theorem sum_weight_insert [Fintype α] (ha : a ∉ s) (hs : s.Nonempty) :
    ∑ q : Finpartition (insert a s), weight q.parts.card = 0 := by
  classical
  rw [← (equiv ha).sum_comp (fun q => weight q.parts.card), Fintype.sum_sigma]
  apply sum_eq_zero
  intro p _
  have hp : 0 < p.parts.card := card_pos.mpr (p.parts_nonempty hs.ne_empty)
  simpa [Fintype.sum_option, nsmul_eq_mul, add_comm] using weight_cancel p.parts.card hp

/-- The ordinary partition weights sum to the upper Möbius boundary value on nonempty sets. -/
theorem sum_weight [Fintype α] (hs : s.Nonempty) :
    ∑ q : Finpartition s, weight q.parts.card = if s.card = 1 then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert x s hx _ =>
    by_cases h : s.Nonempty
    · have hc : (insert x s).card ≠ 1 := by
        rw [card_insert_of_notMem hx]
        have := card_pos.mpr h
        omega
      rw [ite_eq_right hc]
      exact sum_weight_insert hx h
    · rw [not_nonempty_iff_eq_empty.mp h]
      change (∑ q : Finpartition ({x} : Finset α), weight q.parts.card) = _
      let t := Finpartition.indiscrete (a := ({x} : Finset α)) (by simp)
      rw [Fintype.sum_eq_single t]
      · simp [t, weight]
      · intro q hq
        exfalso
        apply hq
        apply Finpartition.ext
        change q.parts = {{x}}
        ext B
        simp only [mem_singleton]
        constructor
        · intro hB
          have h := (Finset.isAtom_singleton x).le_iff.mp (q.le hB)
          exact h.resolve_left (q.ne_bot hB)
        · rintro rfl
          obtain ⟨B, hB, hxB⟩ := q.exists_mem (mem_singleton_self x)
          have he := singleton_subset_iff.mpr hxB |>.antisymm (q.le hB)
          exact he.symm ▸ hB

end Insertion
end SaganMobius
