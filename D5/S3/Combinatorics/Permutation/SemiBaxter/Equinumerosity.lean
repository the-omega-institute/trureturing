/- GID: D5/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Perm]
   utility: none
   digest: The literal vincular patterns 14-2-3 and 2-14-3 have equal avoidance counts at every size. -/

import D5.S3.Combinatorics.Permutation.SemiBaxter.Insertion
import D5.S3.Combinatorics.Permutation.SemiBaxter.BlockDistribution
import D5.S3.Combinatorics.Permutation.SemiBaxter.AdjacentSwap
import D5.S3.Combinatorics.WeakAscent.WeakAscentSemiBaxter
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.SemiBaxter.Equinumerosity

open scoped BigOperators
open Insertion BlockDistribution AdjacentSwap
open D5.S3.Combinatorics.WeakAscent
open WeakAscentDefs WeakAscentCounting WeakAscentStates WeakAscentChildren

noncomputable section
open Classical

variable {n : ℕ}

/-- Count the old positions satisfying a predicate. -/
private def countPositions {m : ℕ} (P : Fin m → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

private theorem count_congr {m : ℕ} {P Q : Fin m → Prop} (h : ∀ x, P x ↔ Q x) :
    countPositions P = countPositions Q := by
  congr 1
  exact funext fun x => propext (h x)

private theorem count_pos {m : ℕ} {P : Fin m → Prop} {x : Fin m} (h : P x) :
    0 < countPositions P := by
  classical
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private theorem count_empty {m : ℕ} {P : Fin m → Prop} (h : ∀ x, ¬ P x) :
    countPositions P = 0 := by
  classical
  unfold countPositions
  have he : Finset.univ.filter P = ∅ := by ext x; simp [h x]
  simp [he]

private theorem count_split {m : ℕ} (P Q : Fin m → Prop) :
    countPositions P =
      countPositions (fun x => P x ∧ Q x) + countPositions (fun x => P x ∧ ¬ Q x) := by
  classical
  let s := (Finset.univ : Finset (Fin m)).filter P
  have filter_eq (R : Fin m → Prop) :
      @Finset.filter _ (fun x => P x ∧ R x) (fun _ => Classical.propDecidable _) Finset.univ =
        s.filter R := by
    ext x
    simp [s]
  unfold countPositions
  rw [filter_eq Q, filter_eq (fun x => ¬ Q x), Finset.card_filter_add_card_filter_not]

private theorem count_disjoint {m : ℕ} (P Q : Fin m → Prop) (h : ∀ x, ¬ (P x ∧ Q x)) :
    countPositions (fun x => P x ∨ Q x) = countPositions P + countPositions Q := by
  classical
  unfold countPositions
  let s := (Finset.univ : Finset (Fin m))
  have he : @Finset.filter _ (fun x => P x ∨ Q x) (fun _ => Classical.propDecidable _) s =
      s.filter P ∪ s.filter Q := by
    ext x
    simp [s]
  rw [he, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun x hp hq =>
    h x ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2⟩

private theorem count_lift (gap : Fin (n + 1)) (P : Fin (n + 1) → Prop) :
    countPositions P =
      countPositions (fun x => P (gap.succAbove x)) + @ite ℕ (P gap) (Classical.propDecidable _) 1 0 := by
  classical
  let s := (Finset.univ.filter fun x => P (gap.succAbove x)).image gap.succAbove
  let t := Finset.univ.filter P
  have hmem (y : Fin (n + 1)) : y ∈ s ↔ P y ∧ y ≠ gap := by
    simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, gap.succAbove_ne x⟩
    · rintro ⟨hy, hg⟩
      obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hg
      exact ⟨x, hy, rfl⟩
  have hcard : s.card = countPositions (fun x => P (gap.succAbove x)) :=
    Finset.card_image_of_injective _ gap.succAbove_right_injective
  by_cases h : P gap
  · have he : t = insert gap s := by
      ext y
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hmem]
      by_cases hy : y = gap <;> simp_all
    change t.card = _
    rw [he, Finset.card_insert_of_notMem (by simp [hmem]), hcard, ite_eq_left h]
  · have he : t = s := by
      ext y
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, hmem]
      exact ⟨fun hy => ⟨hy, fun he => h (he ▸ hy)⟩, And.left⟩
    change t.card = _
    rw [he, hcard, ite_eq_right h, Nat.add_zero]

/-- The actual active-entry count of the block ending at r. -/
private def blockSize (p : Equiv.Perm (Fin n)) (r : Fin n) : ℕ :=
  countPositions fun x => Active p x ∧ BlockEnd p x r

private theorem blockSize_pos {p : Equiv.Perm (Fin n)} {r : Fin n} (h : RightMax p r) :
    0 < blockSize p r :=
  count_pos ⟨rightMax_active h, blockEnd_self h⟩

/-- Right-to-left maxima, listed in position order. -/
private def rightEnds (p : Equiv.Perm (Fin n)) : List (Fin n) := by
  classical
  exact (Finset.univ.filter (RightMax p)).sort

@[simp] private theorem mem_rightEnds (p : Equiv.Perm (Fin n)) (r : Fin n) :
    r ∈ rightEnds p ↔ RightMax p r := by
  classical
  simp [rightEnds]

private theorem sorted_rightEnds (p : Equiv.Perm (Fin n)) : (rightEnds p).SortedLT := by
  classical
  exact Finset.sortedLT_sort _

/-- The actual composition of active-entry counts over the ordered blocks. -/
private def composition (p : Equiv.Perm (Fin n)) : List ℕ :=
  (rightEnds p).map (blockSize p)

private theorem rightEnds_insertMax (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) :
    rightEnds (insertMax p gap) =
      gap :: ((rightEnds p).filter fun r => decide (gap.val ≤ r.val)).map gap.succAbove := by
  apply (sorted_rightEnds _).eq_of_mem_iff
  · have hmono : StrictMono gap.succAbove := fun _ _ => (lift_lt_lift gap _ _).mpr
    apply List.sortedLT_iff_pairwise.mpr
    rw [List.pairwise_cons, List.pairwise_map]
    constructor
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (lift_after gap x).mpr (by simpa using (List.mem_filter.mp hx).2)
    · exact (((sorted_rightEnds p).pairwise).filter _).imp
        (fun {a b} hab => hmono (show a < b from hab))
  · intro y
    rw [mem_rightEnds]
    by_cases h : y = gap
    · subst y
      simp [rightMax_insertMax_at]
    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq h
      rw [rightMax_insertMax_old_iff]
      simp only [List.mem_cons, gap.succAbove_ne, false_or, List.mem_map,
        List.mem_filter, mem_rightEnds, decide_eq_true_eq]
      constructor
      · rintro ⟨hx, hr⟩
        exact ⟨x, ⟨hr, hx⟩, rfl⟩
      · rintro ⟨r, ⟨hr, hg⟩, heq⟩
        have := gap.succAbove_right_injective heq
        subst r
        exact ⟨hg, hr⟩

private theorem blockSize_lift (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) (r : Fin n) :
    blockSize (insertMax p gap) (gap.succAbove r) =
      countPositions (fun x => Active p x ∧ BlockEnd p x r ∧ gap.val ≤ x.val) := by
  classical
  unfold blockSize
  rw [count_lift gap, ite_eq_right]
  · rw [Nat.add_zero]
    apply count_congr
    intro x
    rw [blockEnd_insertMax_old_iff]
    constructor
    · rintro ⟨ha, hg, hr⟩
      exact ⟨(active_insertMax_after_gap_iff p gap x hg).mp ha, hr, hg⟩
    · rintro ⟨ha, hr, hg⟩
      exact ⟨(active_insertMax_after_gap_iff p gap x hg).mpr ha, hg, hr⟩
  · rintro ⟨_, hb⟩
    have h := hb.2.2 gap le_rfl
    have hlt := lt_of_le_of_ne hb.1 (Ne.symm (gap.succAbove_ne r))
    exact h hlt (rightMax_insertMax_at p gap)

private theorem blockSize_new (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) :
    blockSize (insertMax p gap) gap =
      1 + countPositions (fun x =>
        Active (insertMax p gap) (gap.succAbove x) ∧ x.val < gap.val) := by
  classical
  unfold blockSize
  rw [count_lift gap, ite_eq_left ⟨active_insertMax_at p gap,
    blockEnd_self (rightMax_insertMax_at p gap)⟩, Nat.add_comm]
  congr 1
  apply count_congr
  intro x
  rw [blockEnd_insertMax_at_iff, le_iff_lt_or_eq, or_iff_left (gap.succAbove_ne x),
    lift_before]

private theorem composition_insertMax (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) :
    composition (insertMax p gap) =
      blockSize (insertMax p gap) gap ::
        (((rightEnds p).filter fun r => decide (gap.val ≤ r.val)).map fun r =>
          countPositions (fun x => Active p x ∧ BlockEnd p x r ∧ gap.val ≤ x.val)) := by
  unfold composition
  rw [rightEnds_insertMax, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left (fun r _ => blockSize_lift p gap r)

private theorem blockEnd_of_le {p : Equiv.Perm (Fin n)} {x y r : Fin n}
    (hr : BlockEnd p x r) (hxy : x ≤ y) (hyr : y ≤ r) : BlockEnd p y r :=
  ⟨hyr, hr.2.1, fun z hyz hzr => hr.2.2 z (hxy.trans hyz) hzr⟩

private theorem lt_of_later_block {p : Equiv.Perm (Fin n)} {x r s : Fin n}
    (hr : RightMax p r) (hs : BlockEnd p x s) (hrs : r < s) : r < x :=
  lt_of_not_ge (fun hxr => hs.2.2 r hxr hrs hr)

private def sizesAfter (p : Equiv.Perm (Fin n)) (r : Fin n) : List ℕ :=
  (((rightEnds p).filter fun s => decide (r < s)).map (blockSize p))

/-- The number of blocks strictly preceding the one ending at r. -/
private def blocksBefore (p : Equiv.Perm (Fin n)) (r : Fin n) : ℕ :=
  countPositions fun s => RightMax p s ∧ s < r

/-- The number of active positions in the block ending at r up through a. -/
private def activeThrough (p : Equiv.Perm (Fin n)) (r a : Fin n) : ℕ :=
  countPositions fun x => Active p x ∧ BlockEnd p x r ∧ x ≤ a

private theorem blockSize_split (p : Equiv.Perm (Fin n)) (r a : Fin n) :
    blockSize p r = activeThrough p r a +
      countPositions (fun x => Active p x ∧ BlockEnd p x r ∧ a.succ.val ≤ x.val) := by
  unfold blockSize activeThrough
  rw [count_split (fun x => Active p x ∧ BlockEnd p x r) (fun x => x ≤ a)]
  congr 1
  · exact count_congr (fun x => and_assoc)
  · apply count_congr
    intro x
    rw [and_assoc, not_le]
    rfl

private theorem tailSize_eq {p : Equiv.Perm (Fin n)} {a r s : Fin n}
    (hr : BlockEnd p a r) (hrs : r < s) :
    countPositions (fun x => Active p x ∧ BlockEnd p x s ∧ a.succ.val ≤ x.val) =
      blockSize p s := by
  apply count_congr
  intro x
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  exact show a < x from hr.1.trans_lt (lt_of_later_block hr.2.1 h.2 hrs)

private theorem rightEnds_after_nonterminal {p : Equiv.Perm (Fin n)} {a r : Fin n}
    (hr : BlockEnd p a r) (har : a < r) :
    ((rightEnds p).filter fun s => decide (a < s)) =
      r :: ((rightEnds p).filter fun s => decide (r < s)) := by
  have hsorted : ((rightEnds p).filter (fun s => decide (a < s))).SortedLT :=
    List.sortedLT_iff_pairwise.mpr ((sorted_rightEnds p).pairwise.filter _)
  apply hsorted.eq_of_mem_iff
  · apply List.sortedLT_iff_pairwise.mpr
    rw [List.pairwise_cons]
    exact ⟨fun s hs => by simpa using (List.mem_filter.mp hs).2,
      (sorted_rightEnds p).pairwise.filter _⟩
  · intro s
    simp only [List.mem_filter, List.mem_cons, mem_rightEnds, decide_eq_true_eq]
    constructor
    · rintro ⟨hs, has⟩
      rcases lt_trichotomy s r with hlt | heq | hgt
      · exact (hr.2.2 s has.le hlt hs).elim
      · exact Or.inl heq
      · exact Or.inr ⟨hs, hgt⟩
    · rintro (rfl | ⟨hs, hrs⟩)
      · exact ⟨hr.2.1, har⟩
      · exact ⟨hs, har.trans hrs⟩

private theorem newSize_after_nonterminal {p : Equiv.Perm (Fin n)} {a r : Fin n}
    (hr : BlockEnd p a r) (har : a < r) :
    blockSize (insertMax p a.succ) a.succ =
      blocksBefore p r + 1 + activeThrough p r a := by
  rw [blockSize_new]
  have hset :
      countPositions (fun x =>
        Active (insertMax p a.succ) (a.succ.succAbove x) ∧ x.val < a.succ.val) =
      countPositions (fun x => (RightMax p x ∧ x < r) ∨
        (Active p x ∧ BlockEnd p x r ∧ x ≤ a)) := by
    apply count_congr
    intro x
    constructor
    · rintro ⟨hx, hxa⟩
      have hxa' : x ≤ a := Nat.le_of_lt_succ hxa
      obtain ⟨s, hs⟩ := blockEnd_exists p x
      obtain ⟨hactive, h⟩ := (active_insertMax_old_iff_blockEnd hs a.succ).mp hx
      rcases h with hxs | hsg
      · subst s
        exact Or.inl ⟨hs.2.1, hxa'.trans_lt har⟩
      · have hsr := blockEnd_unique (blockEnd_of_le hs hxa' (show a < s from hsg).le) hr
        exact Or.inr ⟨hactive, hsr ▸ hs, hxa'⟩
    · rintro (⟨hx, hxr⟩ | ⟨hx, hxr, hxa⟩)
      · have hxa : x ≤ a := by
          by_contra! hax
          exact hr.2.2 x hax.le hxr hx
        exact ⟨(active_insertMax_old_iff_blockEnd (blockEnd_self hx) a.succ).mpr
          ⟨rightMax_active hx, Or.inl rfl⟩, Nat.lt_succ_of_le hxa⟩
      · exact ⟨(active_insertMax_old_iff_blockEnd hxr a.succ).mpr
          ⟨hx, Or.inr (show a < r from har)⟩, Nat.lt_succ_of_le hxa⟩
  rw [hset, count_disjoint]
  · unfold blocksBefore activeThrough
    omega
  · rintro x ⟨⟨hx, hxr⟩, _, hend, _⟩
    exact (ne_of_lt hxr) (blockEnd_unique (blockEnd_self hx) hend)

private theorem newSize_after_terminal {p : Equiv.Perm (Fin n)} {a : Fin n}
    (ha : RightMax p a) :
    blockSize (insertMax p a.succ) a.succ = blocksBefore p a + 2 := by
  rw [blockSize_new]
  have hset :
      countPositions (fun x =>
        Active (insertMax p a.succ) (a.succ.succAbove x) ∧ x.val < a.succ.val) =
      countPositions (fun x => (RightMax p x ∧ x < a) ∨ x = a) := by
    apply count_congr
    intro x
    constructor
    · rintro ⟨hx, hxa⟩
      have hxa' : x ≤ a := Nat.le_of_lt_succ hxa
      obtain ⟨s, hs⟩ := blockEnd_exists p x
      obtain ⟨_, h⟩ := (active_insertMax_old_iff_blockEnd hs a.succ).mp hx
      rcases h with hxs | hsg
      · subst s
        exact (lt_or_eq_of_le hxa').imp (fun hlt => ⟨hs.2.1, hlt⟩) id
      · exact (hs.2.2 a hxa' (show a < s from hsg) ha).elim
    · rintro (⟨hx, hxa⟩ | heq)
      · exact ⟨(active_insertMax_old_iff_blockEnd (blockEnd_self hx) a.succ).mpr
          ⟨rightMax_active hx, Or.inl rfl⟩, Nat.lt_succ_of_le hxa.le⟩
      · subst x
        exact ⟨(active_insertMax_old_iff_blockEnd (blockEnd_self ha) a.succ).mpr
          ⟨rightMax_active ha, Or.inl rfl⟩, Nat.lt_succ_self _⟩
  rw [hset, count_disjoint]
  · have hone : countPositions (fun x : Fin n => x = a) = 1 := by
      classical
      unfold countPositions
      have he : @Finset.filter _ (fun x : Fin n => x = a)
          (fun _ => Classical.propDecidable _) Finset.univ = {a} := by
        ext x
        simp
      simp [he]
    rw [hone]
    unfold blocksBefore
    omega
  · rintro x ⟨⟨_, hxa⟩, rfl⟩
    exact (lt_irrefl _) hxa

/-- Front gap: prepend a block of size one. -/
private theorem composition_insertMax_front (p : Equiv.Perm (Fin n)) :
    composition (insertMax p 0) = 1 :: composition p := by
  rw [composition_insertMax, blockSize_new]
  have hzero : countPositions (fun x : Fin n =>
      Active (insertMax p 0) ((0 : Fin (n + 1)).succAbove x) ∧
        x.val < (0 : Fin (n + 1)).val) = 0 := by
    apply count_empty
    simp
  rw [hzero, Nat.add_zero]
  change [1] ++ _ = [1] ++ _
  congr 1
  simp [blockSize]

/-- Insert after a nonterminal in its block. For an active insertion entry,
the one-based block number is blocksBefore + 1 and its one-based active
rank in that block is activeThrough. -/
private theorem composition_insertMax_after_nonterminal {p : Equiv.Perm (Fin n)} {a r : Fin n}
    (hr : BlockEnd p a r) (har : a < r) :
    composition (insertMax p a.succ) =
      (blocksBefore p r + 1 + activeThrough p r a) ::
        (blockSize p r - activeThrough p r a) :: sizesAfter p r := by
  rw [composition_insertMax, newSize_after_nonterminal hr har]
  change _ :: (((rightEnds p).filter fun s => decide (a < s)).map fun s =>
    countPositions (fun x => Active p x ∧ BlockEnd p x s ∧ a.succ.val ≤ x.val)) = _
  rw [rightEnds_after_nonterminal hr har, List.map_cons]
  simp only [List.cons.injEq, true_and]
  constructor
  · have hs := blockSize_split p r a
    omega
  · apply List.map_congr_left
    intro s hs
    exact tailSize_eq hr (of_decide_eq_true (List.mem_filter.mp hs).2)

/-- Insert after the terminal maximum of a block. -/
private theorem composition_insertMax_after_terminal {p : Equiv.Perm (Fin n)} {r : Fin n}
    (hr : RightMax p r) :
    composition (insertMax p r.succ) = (blocksBefore p r + 2) :: sizesAfter p r := by
  rw [composition_insertMax, newSize_after_terminal hr]
  congr 1
  apply List.map_congr_left
  intro s hs
  exact tailSize_eq (blockEnd_self hr) (of_decide_eq_true (List.mem_filter.mp hs).2)

private theorem activeThrough_lt_size {p : Equiv.Perm (Fin n)} {a r : Fin n}
    (hr : BlockEnd p a r) (har : a < r) : activeThrough p r a < blockSize p r := by
  rw [blockSize_split p r a]
  exact Nat.lt_add_of_pos_right (count_pos (x := r)
    ⟨rightMax_active hr.2.1, blockEnd_self hr.2.1, show a < r from har⟩)

@[simp] private theorem composition_empty (p : Equiv.Perm (Fin 0)) :
    composition p = [] := by
  have h : rightEnds p = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x => x.elim0)
  simp [composition, h]


/-- The counting module stores each positive part by its predecessor. -/
private def encode (v : List ℕ) : Blocks := v.map Nat.pred

private def blocks (p : Equiv.Perm (Fin n)) : Blocks := encode (composition p)

private theorem encode_cons (k : ℕ) (v : List ℕ) :
    encode (k :: v) = k.pred :: encode v := rfl

private theorem cuts_cons_split {M : Type} [AddCommMonoid M]
    (f : ℕ → Blocks → M) (a : ℕ) (v : Blocks) :
    cuts f (a :: v) =
      f 0 (a :: v) +
        ((∑ d ∈ Finset.range a, f (d + 1) ((a - (d + 1)) :: v)) +
          cuts (fun j w => f (j + 1) w) v) := by
  rw [cuts, Finset.sum_range_succ']
  simp [add_assoc, add_comm]

/-- The zero-based position in the increasing order on a finite set. -/
private def rankIn (s : Finset (Fin n)) (a : Fin n) : ℕ :=
  (s.filter (· ≤ a)).card - 1

private theorem rankIn_succ {s : Finset (Fin n)} {a : Fin n} (ha : a ∈ s) :
    rankIn s a + 1 = (s.filter (· ≤ a)).card := by
  have h : 0 < (s.filter (· ≤ a)).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
  unfold rankIn
  omega

private theorem sum_rankIn {M : Type} [AddCommMonoid M]
    (s : Finset (Fin n)) (f : Fin n → M) (g : ℕ → M)
    (h : ∀ a ∈ s, f a = g (rankIn s a)) :
    ∑ a ∈ s, f a = ∑ d ∈ Finset.range s.card, g d := by
  have maps : Set.MapsTo (rankIn s) (↑s) (↑(Finset.range s.card)) := by
    intro a ha
    have hle := Finset.card_le_card (Finset.filter_subset (· ≤ a) s)
    have hr := rankIn_succ (Finset.mem_coe.mp ha)
    exact Finset.mem_range.mpr (by omega)
  have ordered : ∀ a b, b ∈ s → a < b → (s.filter (· ≤ a)).card <
      (s.filter (· ≤ b)).card := by
    intro a b hb hab
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hxs, hxa⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxs, hxa.trans hab.le⟩
    · intro he
      have hmem : b ∈ s.filter (· ≤ b) := Finset.mem_filter.mpr ⟨hb, le_rfl⟩
      rw [← he] at hmem
      exact (not_le_of_gt hab) (Finset.mem_filter.mp hmem).2
  have inj : Set.InjOn (rankIn s) (↑s) := by
    intro a ha b hb hab
    have hr := rankIn_succ (Finset.mem_coe.mp ha)
    have hs := rankIn_succ (Finset.mem_coe.mp hb)
    rcases lt_trichotomy a b with hlt | he | hgt
    · have := ordered a b hb hlt
      omega
    · exact he
    · have := ordered b a ha hgt
      omega
  exact Finset.sum_nbij (rankIn s) maps inj
    (Finset.surjOn_of_injOn_of_card_le _ maps inj (by simp)) h

private def activeIn (p : Equiv.Perm (Fin n)) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun a => Active p a ∧ BlockEnd p a r

@[simp] private theorem mem_activeIn (p : Equiv.Perm (Fin n)) (r a : Fin n) :
    a ∈ activeIn p r ↔ Active p a ∧ BlockEnd p a r := by
  simp [activeIn]

private theorem activeIn_card (p : Equiv.Perm (Fin n)) (r : Fin n) :
    (activeIn p r).card = blockSize p r := by
  unfold blockSize countPositions
  congr 1
  ext a
  simp

private theorem rankIn_activeIn {p : Equiv.Perm (Fin n)} {r a : Fin n}
    (ha : a ∈ activeIn p r) : rankIn (activeIn p r) a + 1 = activeThrough p r a := by
  rw [rankIn_succ ha, activeThrough, countPositions]
  congr 1
  ext x
  simp [and_assoc]

private theorem rankIn_terminal {p : Equiv.Perm (Fin n)} {r : Fin n}
    (hr : RightMax p r) : rankIn (activeIn p r) r + 1 = blockSize p r := by
  have hb : BlockEnd p r r :=
    ⟨le_rfl, hr, fun _ hle hlt => (not_le_of_gt hlt hle).elim⟩
  have hm : r ∈ activeIn p r := (mem_activeIn _ _ _).mpr ⟨rightMax_active hr, hb⟩
  rw [rankIn_succ hm, ← activeIn_card]
  congr 1
  exact Finset.filter_eq_self.mpr (fun a ha => ((mem_activeIn _ _ _).mp ha).2.1)

private theorem sum_block {M : Type} [AddCommMonoid M]
    (p : Equiv.Perm (Fin n)) {r : Fin n} (hr : RightMax p r) (g : Blocks → M) :
    (∑ a ∈ activeIn p r, g (blocks (insertMax p a.succ))) =
      (∑ d ∈ Finset.range (blockSize p r - 1),
        g ((blocksBefore p r + (d + 1)) ::
          ((blockSize p r - 1) - (d + 1)) :: encode (sizesAfter p r))) +
        g ((blocksBefore p r + 1) :: encode (sizesAfter p r)) := by
  let b := blockSize p r
  let i := blocksBefore p r
  let v := encode (sizesAfter p r)
  let f (d : ℕ) := if d + 1 = b then g ((i + 1) :: v)
    else g ((i + (d + 1)) :: ((b - 1) - (d + 1)) :: v)
  calc
    _ = ∑ d ∈ Finset.range b, f d := by
      rw [← show (activeIn p r).card = b from activeIn_card p r]
      apply sum_rankIn
      intro a ha
      have hblock := ((mem_activeIn _ _ _).mp ha).2
      rcases hblock.1.lt_or_eq with hlt | rfl
      · have hltSize := activeThrough_lt_size hblock hlt
        have hrank := rankIn_activeIn ha
        have hne : rankIn (activeIn p r) a + 1 ≠ b := by
          change activeThrough p r a < b at hltSize
          omega
        dsimp only [f]
        rw [ite_eq_right hne, hrank, blocks, composition_insertMax_after_nonterminal hblock hlt]
        simp only [encode_cons]
        change g ((i + 1 + activeThrough p r a).pred ::
          (b - activeThrough p r a).pred :: v) = _
        have hhead : (i + 1 + activeThrough p r a).pred = i + (activeThrough p r a) := by
          rw [Nat.pred_eq_sub_one]
          omega
        have htail : (b - activeThrough p r a).pred = b - 1 - activeThrough p r a := by
          rw [Nat.pred_eq_sub_one]
          omega
        rw [hhead, htail]
      · dsimp only [f]
        rw [ite_eq_left (rankIn_terminal hr), blocks, composition_insertMax_after_terminal hr]
        simp only [encode_cons]
        rfl
    _ = _ := by
      have hpos : 0 < b := blockSize_pos hr
      have hb : b = (b - 1) + 1 := by omega
      conv_lhs => rw (occs := [1]) [hb]
      rw [Finset.sum_range_succ]
      have htail : f (b - 1) = g ((i + 1) :: v) := ite_eq_left hb.symm
      rw [htail]
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Finset.mem_range.mp hd
      exact ite_eq_right (by omega)

private def blockOf (p : Equiv.Perm (Fin n)) (a : Fin n) : Fin n :=
  (blockEnd_exists p a).choose

private theorem blockOf_eq_iff (p : Equiv.Perm (Fin n)) (a r : Fin n) :
    blockOf p a = r ↔ BlockEnd p a r := by
  have h := (blockEnd_exists p a).choose_spec
  change BlockEnd p a (blockOf p a) at h
  exact ⟨fun he => he ▸ h, blockEnd_unique h⟩

private theorem sum_active_by_block {M : Type} [AddCommMonoid M]
    (p : Equiv.Perm (Fin n)) (f : Fin n → M) :
    ∑ a ∈ Finset.univ.filter (Active p), f a =
      ((rightEnds p).map fun r => ∑ a ∈ activeIn p r, f a).sum := by
  have hn : (rightEnds p).Nodup := (sorted_rightEnds p).pairwise.nodup
  rw [← List.sum_toFinset _ hn]
  have hm (a : Fin n) (_ : a ∈ Finset.univ.filter (Active p)) :
      blockOf p a ∈ (rightEnds p).toFinset :=
    List.mem_toFinset.mpr ((mem_rightEnds _ _).mpr ((blockOf_eq_iff p a _).mp rfl).2.1)
  rw [← Finset.sum_fiberwise_of_maps_to hm f]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr _ fun _ _ => rfl
  ext a
  simp [blockOf_eq_iff]

private theorem split_block_positions (p : Equiv.Perm (Fin n)) (pre rest : List (Fin n))
    (r : Fin n) (hs : rightEnds p = pre ++ r :: rest) :
    blocksBefore p r = pre.length ∧ sizesAfter p r = rest.map (blockSize p) := by
  have hsort := (sorted_rightEnds p).pairwise
  rw [hs, List.pairwise_append, List.pairwise_cons] at hsort
  have hpre (x) (hx : x ∈ pre) : x < r := hsort.2.2 x hx r (by simp)
  have hrest (x) (hx : x ∈ rest) : r < x := hsort.2.1.1 x hx
  have hb : (rightEnds p).filter (fun x => decide (x < r)) = pre := by
    rw [hs, List.filter_append, List.filter_cons]
    have hp := List.filter_eq_self.mpr (fun x hx => decide_eq_true (hpre x hx))
    have hr : rest.filter (fun x => decide (x < r)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => fun h => (hrest x hx).not_gt (of_decide_eq_true h))
    simp [hp, hr]
  have ha : (rightEnds p).filter (fun x => decide (r < x)) = rest := by
    rw [hs, List.filter_append, List.filter_cons]
    have hp : pre.filter (fun x => decide (r < x)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => fun h => (hpre x hx).not_gt (of_decide_eq_true h))
    have hr := List.filter_eq_self.mpr (fun x hx => decide_eq_true (hrest x hx))
    simp [hp, hr]
  refine ⟨?_, by simp [sizesAfter, ha]⟩
  unfold blocksBefore countPositions
  rw [← List.toFinset_card_of_nodup hsort.1.nodup, ← hb]
  congr 1
  ext x
  simp

private theorem cuts_rightEnds {M : Type} [AddCommMonoid M]
    (p : Equiv.Perm (Fin n)) (g : Blocks → M)
    (pre rest : List (Fin n)) (hs : rightEnds p = pre ++ rest) :
    g (pre.length :: encode (rest.map (blockSize p))) +
      (rest.map fun r => ∑ a ∈ activeIn p r, g (blocks (insertMax p a.succ))).sum =
    cuts (fun j w => g ((pre.length + j) :: w)) (encode (rest.map (blockSize p))) := by
  induction rest generalizing pre with
  | nil => simp [encode, cuts]
  | cons r rest ih =>
    have hr : RightMax p r := (mem_rightEnds _ _).mp (by rw [hs]; simp)
    obtain ⟨hbefore, hafter⟩ := split_block_positions p pre rest r hs
    have hs' : rightEnds p = (pre ++ [r]) ++ rest := by simpa using hs
    have htail := ih (pre ++ [r]) hs'
    simp only [List.length_append, List.length_singleton] at htail
    simp only [List.map_cons, List.sum_cons, encode_cons]
    rw [sum_block p hr, hbefore, hafter, cuts_cons_split]
    simp only [Nat.pred_eq_sub_one, Nat.add_zero]
    rw [add_assoc, htail]
    congr 1
    congr 1
    congr 1
    funext j w
    congr 2
    omega

private def gapEquiv (p : Equiv.Perm (Fin n)) :
    Unit ⊕ {a : Fin n // Active p a} ≃ {gap : Fin (n + 1) // LegalGap p gap} :=
  Equiv.ofBijective
    (fun x => match x with
      | .inl _ => ⟨0, Or.inl rfl⟩
      | .inr a => ⟨a.val.succ, Or.inr ⟨a.val, rfl, a.property⟩⟩)
    ⟨by
      intro x y he
      have hv := congrArg Subtype.val he
      cases x with
      | inl x =>
        cases x
        cases y with
        | inl y => cases y; rfl
        | inr y => exact ((Fin.succ_ne_zero y.val) hv.symm).elim
      | inr x =>
        cases y with
        | inl y => exact ((Fin.succ_ne_zero x.val) hv).elim
        | inr y => exact congrArg Sum.inr (Subtype.ext (Fin.succ_injective _ hv)),
    by
      rintro ⟨gap, hzero | ⟨a, ha, hactive⟩⟩
      · exact ⟨.inl (), Subtype.ext hzero.symm⟩
      · exact ⟨.inr ⟨a, hactive⟩, Subtype.ext ha.symm⟩⟩

/-- The sum takes one term for each legal gap, including repeated child compositions. -/
private theorem sum_legal_gaps {M : Type} [AddCommMonoid M]
    (p : Equiv.Perm (Fin n)) (g : Blocks → M) :
    (∑ gap : {gap : Fin (n + 1) // LegalGap p gap},
      g (blocks (insertMax p gap.val))) =
      cuts (fun j w => g (j :: w)) (blocks p) := by
  let e := gapEquiv p
  rw [← e.sum_comp (fun gap => g (blocks (insertMax p gap.val))), Fintype.sum_sum_type]
  change (∑ _ : Unit, g (blocks (insertMax p 0))) +
    (∑ a : {a : Fin n // Active p a}, g (blocks (insertMax p a.val.succ))) = _
  rw [Fintype.sum_unique, ← Finset.sum_subtype (Finset.univ.filter (Active p))
    (by simp) (fun a => g (blocks (insertMax p a.succ))), sum_active_by_block]
  have hfront : blocks (insertMax p 0) = 0 :: blocks p := by
    simp [blocks, composition_insertMax_front, encode_cons]
  rw [hfront]
  simpa [blocks, composition] using cuts_rightEnds p g [] (rightEnds p) rfl

abbrev Avoider (n : ℕ) := {p : Equiv.Perm (Fin n) // Avoids1423 p}

/-- Push forward the finite avoider level to the distribution of its encoded blocks. -/
def level (n : ℕ) : V := ∑ p : Avoider n, basis (blocks p.val)

private theorem level_zero : level 0 = F 0 := by
  have h (p : Equiv.Perm (Fin 0)) : Avoids1423 p := by
    rintro ⟨a, _, _, _, _⟩
    exact a.elim0
  let : Unique (Avoider 0) :=
    ⟨⟨⟨Equiv.refl _, h _⟩⟩, fun _ => Subsingleton.elim _ _⟩
  simp [level, blocks, encode, F]

private theorem level_step (n : ℕ) : level (n + 1) = T (level n) := by
  rw [level, ← (avoiderLevelEquiv n).sum_comp (fun q => basis (blocks q.val)),
    Fintype.sum_sigma, level, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ gap : {gap : Fin (n + 1) // LegalGap p.val gap},
    basis (blocks (insertMax p.val gap.val))) = T (basis (blocks p.val))
  rw [sum_legal_gaps]
  simp [T]

theorem level_eq (n : ℕ) : level n = F n := by
  induction n with
  | zero => exact level_zero
  | succ n ih => rw [level_step, ih, F]

/-- Cardinality of the finite permutation type defined by the literal adjacent pattern. -/
private theorem avoider_count (n : ℕ) : Fintype.card (Avoider n) = semiCount n := by
  have htotal : total (level n) = (Fintype.card (Avoider n) : ℤ) := by
    simp [level, total, map_sum]
  exact_mod_cast htotal.symm.trans ((congrArg total (level_eq n)).trans (all_levels_count n))


/-- Count the one-based 14-2-3 avoiders via the equivalent finite permutation type. -/
private theorem literal_1423_ncard (n : ℕ) : (avoiding Literal1423 n).ncard = semiCount n := by
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (literalAvoiderEquiv n).symm).trans
    (Nat.card_eq_fintype_card.trans (avoider_count n))

private theorem weakAvoiders_ncard (n : ℕ) : (weakAvoiders n).ncard = semiCount n := by
  cases n with
  | zero =>
    have h : weakAvoiders 0 = {[]} := by
      ext e
      cases e <;> simp [weakAvoiders, IsWeakAscent, Contains210]
    simp [h, semiCount]
  | succ n =>
    have h : weakAvoiders (n + 1) = weakExtensions [0] n := by
      ext e
      change e ∈ weakAvoiders (n + 1) ↔
        e ∈ weakAvoiders (1 + n) ∧ e.take 1 = [0]
      rw [Nat.add_comm 1 n]
      refine ⟨fun he => ⟨he, ?_⟩, And.left⟩
      cases e with
      | nil => have hlen := he.1; simp at hlen
      | cons a rest =>
        have ha := he.2.1 0 (by simp)
        simpa using ha
    have hroot : IsWeakAscent [0] := by
      intro i hi
      have : i = 0 := by simpa using hi
      subst i
      simp
    have hav : ¬ Contains210 [0] := by
      rintro ⟨i, j, k, hij, hjk, hk, _⟩
      simp only [List.length_singleton] at hk
      omega
    have hlabel : weakLabel [0] = (1, 1) := by
      simp [weakLabel, inversionBottom, wasc]
    rw [h, weak_extensions_count n [0] (by simp) hroot hav, hlabel]
    rfl

/-- Both literal one-based word counts agree at every size, including zero. -/
theorem result (n : ℕ) :
    (avoiding Literal1423 n).ncard = (avoiding ContainsV2143 n).ncard := by
  calc
    (avoiding Literal1423 n).ncard = semiCount n := literal_1423_ncard n
    _ = (weakAvoiders n).ncard := (weakAvoiders_ncard n).symm
    _ = (permAvoiders n).ncard := WeakAscentSemiBaxter.result n
    _ = (avoiding ContainsV2143 n).ncard := middle_patterns_ncard n


end

end D5.S3.Combinatorics.Permutation.SemiBaxter.Equinumerosity
