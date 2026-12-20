/- GID: D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/TreeRecords/RecordBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Record blocks and legal attachments of rooted labelled trees. -/

import D5.S3.Combinatorics.Graph.CayleyColoring.RootedCoordinates
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Find

set_option autoImplicit false

namespace DuchiLillo

open Function Finset

/-- The labels of a rooted tree of order `n + 1`. -/
abbrev Label (n : ℕ) := Fin (n + 1)

/-- Every vertex has a finite parent path to the root, which fixes itself. -/
@[ext]
structure Tree (n : ℕ) where
  parent : Label n → Label n
  parent_zero : parent 0 = 0
  reaches_zero : ∀ x, ∃ k : ℕ, parent^[k] x = 0

variable {n : ℕ}

/-- Reflexive reachability along parent edges. -/
def Reaches (p : Label n → Label n) (x y : Label n) : Prop :=
  ∃ k : ℕ, p^[k] x = y

namespace Reaches

theorem eq_or_parent {p : Label n → Label n} {x y : Label n}
    (h : Reaches p x y) : y = x ∨ Reaches p (p x) y := by
  obtain ⟨_ | k, hk⟩ := h
  · exact Or.inl hk.symm
  · exact Or.inr ⟨k, by simpa only [iterate_succ_apply] using hk⟩

end Reaches

namespace Tree
variable (T : Tree n)

def height (x : Label n) : ℕ := Nat.find (T.reaches_zero x)

private def cayleyCoordinates : CayleyParent.RootMap (0 : Label n) :=
  ⟨T.parent, T.parent_zero, T.reaches_zero⟩

private theorem height_eq_cayleyDepth (x : Label n) :
    T.height x = CayleyParent.depth 0 T.cayleyCoordinates x := by
  let hitsRoot := fun k : ℕ => T.parent^[k] x = 0
  exact @Nat.find_congr' hitsRoot hitsRoot
    (fun _ => inferInstanceAs (Decidable (_ = (0 : Label n))))
    (fun k => Classical.propDecidable (hitsRoot k))
    (T.reaches_zero x) (T.reaches_zero x) (fun {_} => Iff.rfl)

theorem iterate_height (x : Label n) : T.parent^[T.height x] x = 0 :=
  T.height_eq_cayleyDepth x ▸ CayleyParent.depth_hits 0 T.cayleyCoordinates x

@[local simp] theorem height_eq_zero (x : Label n) : T.height x = 0 ↔ x = 0 := by
  rw [T.height_eq_cayleyDepth x]
  exact CayleyParent.depth_zero 0 T.cayleyCoordinates x

theorem height_parent (x : Label n) : T.height (T.parent x) = T.height x - 1 := by
  by_cases hx : x = 0
  · simp [hx, T.parent_zero, (T.height_eq_zero 0).mpr rfl]
  · rw [T.height_eq_cayleyDepth (T.parent x), T.height_eq_cayleyDepth x,
      CayleyParent.depth_step 0 T.cayleyCoordinates hx]
    exact (Nat.add_sub_cancel _ _).symm

theorem height_parent_lt {x : Label n} (hx : x ≠ 0) :
    T.height (T.parent x) < T.height x := by
  rw [T.height_eq_cayleyDepth (T.parent x), T.height_eq_cayleyDepth x,
    CayleyParent.depth_step 0 T.cayleyCoordinates hx]
  exact Nat.lt_succ_self _

theorem height_iterate (x : Label n) (k : ℕ) :
    T.height (T.parent^[k] x) = T.height x - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', T.height_parent, ih]
    omega

theorem not_reaches_from_parent_self {x : Label n} (hx : x ≠ 0) :
    ¬ Reaches T.parent (T.parent x) x := by
  rintro ⟨k, hk⟩
  have hh := T.height_iterate (T.parent x) k
  rw [hk] at hh
  exact (not_lt_of_ge (hh.trans_le (Nat.sub_le _ _))) (T.height_parent_lt hx)

private theorem height_le (x : Label n) : T.height x ≤ n := by
  let orbit : Fin (T.height x + 1) → Label n := fun k => T.parent^[k.val] x
  have hinj : Injective orbit := by
    intro i j h
    have hh := congrArg T.height h
    change T.height (T.parent^[i.val] x) = T.height (T.parent^[j.val] x) at hh
    rw [T.height_iterate, T.height_iterate] at hh
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hc := Fintype.card_le_of_injective orbit hinj
  simpa only [Fintype.card_fin, Nat.succ_le_succ_iff] using hc

private theorem reaches_iff_bounded {x y : Label n} :
    Reaches T.parent x y ↔ ∃ k : Label n, T.parent^[k.val] x = y := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases h : k ≤ T.height x
    · exact ⟨⟨k, Nat.lt_succ_of_le (h.trans (T.height_le x))⟩, hk⟩
    · have hy : y = 0 := by
        apply (T.height_eq_zero y).mp
        rw [← hk, T.height_iterate]
        omega
      exact ⟨⟨T.height x, Nat.lt_succ_of_le (T.height_le x)⟩, hy ▸ T.iterate_height x⟩
  · rintro ⟨k, hk⟩
    exact ⟨k.val, hk⟩

/-- The root of the record block of `x`, given by the path maximum. -/
def block (x : Label n) : Label n :=
  (univ : Finset (Label n)).sup fun k => T.parent^[k.val] x

theorem block_reached (x : Label n) : Reaches T.parent x (T.block x) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup (univ : Finset (Label n))
    ⟨0, mem_univ _⟩ (fun k => T.parent^[k.val] x)
  exact ⟨k.val, hk.symm⟩

theorem le_block {x y : Label n} (hy : Reaches T.parent x y) : y ≤ T.block x := by
  obtain ⟨k, rfl⟩ := (T.reaches_iff_bounded).mp hy
  exact Finset.le_sup (f := fun k : Label n => T.parent^[k.val] x) (mem_univ k)

private theorem block_le {x z : Label n} (h : ∀ y, Reaches T.parent x y → y ≤ z) :
    T.block x ≤ z := h _ (T.block_reached x)

theorem le_block_self (x : Label n) : x ≤ T.block x := T.le_block (CayleyParent.hits_refl _ _)

@[simp] theorem block_zero : T.block 0 = 0 := by
  apply le_antisymm _ (T.le_block_self 0)
  exact T.block_le (by rintro y ⟨k, rfl⟩; rw [iterate_fixed T.parent_zero])

theorem block_eq_max (x : Label n) : T.block x = max x (T.block (T.parent x)) := by
  apply le_antisymm
  · apply T.block_le
    intro y hy
    rcases hy.eq_or_parent with rfl | hy
    · exact le_max_left _ _
    · exact (T.le_block hy).trans (le_max_right _ _)
  · exact max_le (T.le_block_self x)
      (T.le_block (CayleyParent.hits_trans (CayleyParent.hits_step _ _) (T.block_reached (T.parent x))))

/-- The paper's definition, with strict ancestors reached from the parent. -/
def Record (x : Label n) : Prop :=
  x ≠ 0 ∧ ∀ y, Reaches T.parent (T.parent x) y → y < x

theorem record_iff (x : Label n) : T.Record x ↔ T.block (T.parent x) < x := by
  constructor
  · intro hx
    exact hx.2 _ (T.block_reached _)
  · intro hx
    have hn : x ≠ 0 := by
      rintro rfl
      simp [T.parent_zero] at hx
    exact ⟨hn, fun y hy => (T.le_block hy).trans_lt hx⟩

theorem record_of_block_eq {x : Label n} (hx : x ≠ 0) (he : T.block x = x) : T.Record x := by
  have hle : T.block (T.parent x) ≤ x := by
    calc
      T.block (T.parent x) ≤ max x (T.block (T.parent x)) := le_max_right _ _
      _ = T.block x := (T.block_eq_max x).symm
      _ = x := he
  have hne : T.block (T.parent x) ≠ x := by
    intro h
    have hr := T.block_reached (T.parent x)
    rw [h] at hr
    exact T.not_reaches_from_parent_self hx hr
  exact (T.record_iff x).mpr (lt_of_le_of_ne hle hne)

theorem block_eq_iff (x : Label n) : T.block x = x ↔ x = 0 ∨ T.Record x := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (T.record_of_block_eq hx h)
  · rintro (rfl | h)
    · exact T.block_zero
    · rw [T.block_eq_max, max_eq_left (le_of_lt ((T.record_iff x).mp h))]

instance (x : Label n) : Decidable (T.Record x) :=
  decidable_of_iff _ (T.record_iff x).symm

theorem block_idempotent (x : Label n) : T.block (T.block x) = T.block x :=
  le_antisymm (T.block_le fun _ hy => T.le_block (CayleyParent.hits_trans (T.block_reached x) hy))
    (T.le_block_self _)

theorem block_parent_eq_of_internal {x : Label n} (h : T.block x ≠ x) :
    T.block (T.parent x) = T.block x := by
  rw [T.block_eq_max x] at h ⊢
  rcases le_total x (T.block (T.parent x)) with hle | hle
  · exact (max_eq_right hle).symm
  · exact False.elim (h (max_eq_left hle))

theorem block_top : T.block (Fin.last n) = Fin.last n :=
  le_antisymm (Fin.le_last _) (T.le_block_self _)

/-- Consecutive roots of blocks, including the extra head 0 as a boundary. -/
def Consecutive (a b : Label n) : Prop :=
  T.block a = a ∧ T.block b = b ∧ a < b ∧
    ∀ c, T.block c = c → a < c → b ≤ c

/-- The two positive records are consecutive in label order and the smaller
is a strict ancestor of the larger. -/
def DoublyRecordCovering (a b : Label n) : Prop :=
  T.Record a ∧ T.Record b ∧ a < b ∧
    (¬ ∃ c, T.Record c ∧ a < c ∧ c < b) ∧ Reaches T.parent (T.parent b) a

def NoPair : Prop := ∀ a b, ¬ T.DoublyRecordCovering a b

theorem consecutive_of_next_le {a b : Label n}
    (ha : T.block a = a) (hb : T.block b = b) (hab : a < b)
    (h : ∀ c, T.block c = c → c < b → c ≤ a) : T.Consecutive a b :=
  ⟨ha, hb, hab, fun c hc hac => le_of_not_gt fun hcb => (not_le_of_gt hac) (h c hc hcb)⟩

theorem Consecutive.prev_le {T : Tree n} {a b : Label n}
    (hab : T.Consecutive a b) {c : Label n} (hc : T.block c = c) (hcb : c < b) :
    c ≤ a := le_of_not_gt fun hac => (not_le_of_gt hcb) (hab.2.2.2 c hc hac)

theorem attachment_le_of_consecutive {a b : Label n} (h : T.Consecutive a b) :
    T.block (T.parent b) ≤ a := by
  have hrec := T.record_of_block_eq (ne_of_gt (Fin.zero_le a |>.trans_lt h.2.2.1)) h.2.1
  exact h.prev_le (T.block_idempotent _) ((T.record_iff b).mp hrec)

theorem pair_iff_attachment {a b : Label n} :
    T.DoublyRecordCovering a b ↔
      a ≠ 0 ∧ T.Consecutive a b ∧ T.block (T.parent b) = a := by
  constructor
  · rintro ⟨ha, hb, hab, hgap, hreach⟩
    have hcon : T.Consecutive a b := by
      refine ⟨(T.block_eq_iff a).mpr (Or.inr ha), (T.block_eq_iff b).mpr (Or.inr hb),
        hab, fun c hc hac => le_of_not_gt ?_⟩
      intro hcb
      exact hgap ⟨c, T.record_of_block_eq (ne_of_gt ((Fin.zero_le a).trans_lt hac)) hc,
        hac, hcb⟩
    exact ⟨ha.1, hcon, le_antisymm (T.attachment_le_of_consecutive hcon) (T.le_block hreach)⟩
  · rintro ⟨ha, hcon, hp⟩
    refine ⟨T.record_of_block_eq ha hcon.1,
      T.record_of_block_eq (ne_of_gt ((Fin.zero_le a).trans_lt hcon.2.2.1)) hcon.2.1,
      hcon.2.2.1, ?_, ?_⟩
    · rintro ⟨c, hc, hac, hcb⟩
      exact (not_le_of_gt hcb) (hcon.2.2.2 c ((T.block_eq_iff c).mpr (Or.inr hc)) hac)
    · rw [← hp]
      exact T.block_reached _

theorem noPair_iff_earlier :
    T.NoPair ↔ ∀ a b, a ≠ 0 → T.Consecutive a b → T.block (T.parent b) < a := by
  constructor
  · intro h a b ha hab
    exact lt_of_le_of_ne (T.attachment_le_of_consecutive hab)
      (fun he => h a b (T.pair_iff_attachment.mpr ⟨ha, hab, he⟩))
  · intro h a b hp
    obtain ⟨ha, hab, he⟩ := T.pair_iff_attachment.mp hp
    exact (ne_of_lt (h a b ha hab)) he

/-- Valid reattachment keeps each internal edge and sends every nonzero
block root to a vertex of an earlier block. -/
structure LegalReattachment (q : Label n → Label n) : Prop where
  root : q 0 = 0
  internal : ∀ x, T.block x ≠ x → q x = T.parent x
  earlier : ∀ x, T.Record x → T.block (q x) < x

variable {T}

theorem reaches_block_of_internal {q : Label n → Label n}
    (h : ∀ x, T.block x ≠ x → q x = T.parent x) (x : Label n) : Reaches q x (T.block x) := by
  induction x using (measure T.height).wf.induction with
  | h x ih =>
    by_cases he : T.block x = x
    · rw [he]
      exact CayleyParent.hits_refl _ _
    · have hx : x ≠ 0 := by rintro rfl; exact he T.block_zero
      have hreach := ih (T.parent x) (T.height_parent_lt hx)
      rw [T.block_parent_eq_of_internal he, ← h x he] at hreach
      exact CayleyParent.hits_trans (CayleyParent.hits_step _ _) hreach

private theorem LegalReattachment.reaches_root {q : Label n → Label n}
    (h : T.LegalReattachment q) (x : Label n) : Reaches q x 0 := by
  induction x using (measure fun x => (T.block x).val).wf.induction with
  | h x ih =>
    have hreach := reaches_block_of_internal h.internal x
    by_cases hz : T.block x = 0
    · simpa only [hz] using hreach
    · have hr := T.record_of_block_eq hz (T.block_idempotent x)
      have hlt := h.earlier (T.block x) hr
      exact CayleyParent.hits_trans hreach (CayleyParent.hits_trans (CayleyParent.hits_step q (T.block x)) (ih _ hlt))

private theorem LegalReattachment.block_parent_le {q : Label n → Label n}
    (h : T.LegalReattachment q) (x : Label n) : T.block (q x) ≤ T.block x := by
  by_cases hx : T.block x = x
  · rcases (T.block_eq_iff x).mp hx with rfl | hr
    · rw [h.root]
    · exact (h.earlier x hr).le.trans_eq hx.symm
  · rw [h.internal x hx, T.block_parent_eq_of_internal hx]

private theorem LegalReattachment.block_le_of_reaches {q : Label n → Label n}
    (h : T.LegalReattachment q) {x y : Label n} (hr : Reaches q x y) :
    T.block y ≤ T.block x := by
  obtain ⟨k, rfl⟩ := hr
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [iterate_succ_apply']; exact (h.block_parent_le _).trans ih

def reattach (T : Tree n) (q : Label n → Label n) (h : T.LegalReattachment q) : Tree n :=
  ⟨q, h.root, h.reaches_root⟩

@[simp] theorem reattach_parent (T : Tree n) (q : Label n → Label n) (h : T.LegalReattachment q) :
    (T.reattach q h).parent = q := rfl

@[simp] theorem reattach_block (T : Tree n) (q : Label n → Label n) (h : T.LegalReattachment q)
    (x : Label n) : (T.reattach q h).block x = T.block x := by
  apply le_antisymm
  · apply Tree.block_le
    intro y hy
    exact (T.le_block_self y).trans (h.block_le_of_reaches hy)
  · exact (T.reattach q h).le_block (reaches_block_of_internal h.internal x)

@[simp] theorem reattach_record (T : Tree n) (q : Label n → Label n)
    (h : T.LegalReattachment q) (x : Label n) : (T.reattach q h).Record x ↔ T.Record x := by
  by_cases hx : x = 0
  · simp [Record, hx]
  · have sameHead : ∀ S : Tree n, S.Record x ↔ S.block x = x :=
      fun S => ⟨fun hr => (S.block_eq_iff x).mpr (Or.inr hr), S.record_of_block_eq hx⟩
    rw [sameHead, sameHead, T.reattach_block]

end Tree

end DuchiLillo
