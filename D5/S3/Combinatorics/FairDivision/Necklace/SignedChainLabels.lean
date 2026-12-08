/- GID: D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Deletion parity for admissible lists detects alternating signed labels. -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain

/-! The chain-deletion parity identity for the finite Tucker argument. -/

namespace D5.S3.Combinatorics.FairDivision.Necklace.SignedChainLabels

/-- A positive magnitude and a Boolean sign, with `true` denoting positive. -/
@[ext]
structure Label where
  magnitude : Nat
  sign : Bool
  magnitude_pos : 0 < magnitude

/-- Magnitudes are nondecreasing, and ties have the same sign. -/
def Admissible (labels : List Label) : Prop :=
  labels.Pairwise fun a b =>
    a.magnitude ≤ b.magnitude ∧ (a.magnitude = b.magnitude → a.sign = b.sign)

/-- Magnitudes strictly increase, and consecutive signs differ. -/
def Alternating (labels : List Label) : Prop :=
  (labels.Pairwise fun a b => a.magnitude < b.magnitude) ∧
    (labels.IsChain fun a b => a.sign ≠ b.sign)

instance (labels : List Label) : Decidable (Alternating labels) := by
  unfold Alternating
  infer_instance

/-- An alternating list whose first sign is positive. -/
def PositivelyAlternating (labels : List Label) : Prop :=
  Alternating labels ∧ labels.head?.map Label.sign = some true

instance (labels : List Label) : Decidable (PositivelyAlternating labels) := by
  unfold PositivelyAlternating
  infer_instance

/-- The zero-based positions whose deletion leaves a positively alternating list. -/
def successfulDeletions (labels : List Label) : Finset Nat :=
  (Finset.range labels.length).filter fun i => PositivelyAlternating (labels.eraseIdx i)

@[simp]
theorem mem_successful_deletions {labels : List Label} {i : Nat} :
    i ∈ successfulDeletions labels ↔
      i < labels.length ∧ PositivelyAlternating (labels.eraseIdx i) := by
  simp [successfulDeletions]

/-- Count deletions by position. Two deletions can yield identical lists. -/
def successfulDeletionCount (labels : List Label) : Nat :=
  (successfulDeletions labels).card

-- Deleting outside an adjacent pair preserves the pair and its order.
private theorem adjacent_rel_of_erase_idx {α : Type} {r : α → α → Prop}
    {xs : List α} {i k : Nat} (hi : i < xs.length) (hk : k + 1 < xs.length)
    (hne : i ≠ k) (hne' : i ≠ k + 1) (h : (xs.eraseIdx i).IsChain r) :
    r xs[k] xs[k + 1] := by
  have hlen := List.length_eraseIdx_of_lt hi
  by_cases hki : k + 1 < i
  · have hki' : k < i := by omega
    have hp : k + 1 < (xs.eraseIdx i).length := by omega
    simpa only [List.getElem_eraseIdx_of_lt _ hki', List.getElem_eraseIdx_of_lt _ hki]
      using List.isChain_iff_getElem.mp h k hp
  · have hik : i < k := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hp : j + 1 < (xs.eraseIdx i).length := by omega
    have hij : i ≤ j := by omega
    have hij' : i ≤ j + 1 := by omega
    simpa only [List.getElem_eraseIdx_of_ge _ hij, List.getElem_eraseIdx_of_ge _ hij']
      using List.isChain_iff_getElem.mp h j hp

-- When the adjacent entries have the same image, either deletion gives the same mapped list.
private theorem map_erase_idx_eq_of_adjacent {α β : Type} (f : α → β)
    {xs : List α} {k : Nat} (hk : k + 1 < xs.length) (heq : f xs[k] = f xs[k + 1]) :
    (xs.eraseIdx k).map f = (xs.eraseIdx (k + 1)).map f := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hk
    | cons a xs =>
      cases xs with
      | nil => simp at hk
      | cons b xs =>
        change f a = f b at heq
        change f b :: xs.map f = f a :: xs.map f
        rw [heq]
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons a xs =>
      have hk' : k + 1 < xs.length := by
        simp at hk
        omega
      have heq' : f xs[k] = f xs[k + 1] := heq
      simpa only [List.eraseIdx_cons_succ, List.map_cons] using
        congrArg (f a :: ·) (ih hk' heq')

private theorem adjacent_sign_defect {labels : List Label} {k : Nat}
    (hk : k + 1 < labels.length) (heq : labels[k].sign = labels[k + 1].sign)
    {i : Nat} (hi : i < labels.length) (h : Alternating (labels.eraseIdx i)) :
    i = k ∨ i = k + 1 := by
  by_cases hleft : i = k
  · exact Or.inl hleft
  by_cases hright : i = k + 1
  · exact Or.inr hright
  exact False.elim (adjacent_rel_of_erase_idx hi hk hleft hright h.2 heq)

private theorem same_signs_of_adjacent_deletions {labels : List Label} {k : Nat}
    (hk : k + 1 < labels.length) (heq : labels[k].sign = labels[k + 1].sign)
    (hs : labels.Pairwise fun a b => a.magnitude < b.magnitude) :
    PositivelyAlternating (labels.eraseIdx k) ↔
      PositivelyAlternating (labels.eraseIdx (k + 1)) := by
  have hmap := map_erase_idx_eq_of_adjacent Label.sign hk heq
  have iff_mapped_signs (i : Nat) :
      PositivelyAlternating (labels.eraseIdx i) ↔
        ((labels.eraseIdx i).map Label.sign).IsChain (· ≠ ·) ∧
          ((labels.eraseIdx i).map Label.sign).head? = some true := by
    simp only [PositivelyAlternating, Alternating, hs.eraseIdx i, true_and,
      List.isChain_map, List.head?_map]
  rw [iff_mapped_signs, iff_mapped_signs, hmap]

private theorem defect_deletions {labels : List Label} (hadm : Admissible labels)
    (h : ¬ Alternating labels) :
    ∃ k, k + 1 < labels.length ∧
      (∀ i ∈ successfulDeletions labels, i = k ∨ i = k + 1) ∧
      (PositivelyAlternating (labels.eraseIdx k) ↔
        PositivelyAlternating (labels.eraseIdx (k + 1))) := by
  by_cases hs : labels.Pairwise (fun a b => a.magnitude < b.magnitude)
  · -- A sign defect survives outside the pair. Both deletions retain strict magnitudes.
    have hsign : ¬ labels.IsChain (fun a b => a.sign ≠ b.sign) :=
      fun ha => h ⟨hs, ha⟩
    obtain ⟨k, hk, hne⟩ := List.exists_not_getElem_of_not_isChain hsign
    have heq : labels[k].sign = labels[k + 1].sign := Decidable.not_not.mp hne
    refine ⟨k, hk, ?_, same_signs_of_adjacent_deletions hk heq hs⟩
    intro i hi
    obtain ⟨hi, ha⟩ := mem_successful_deletions.mp hi
    exact adjacent_sign_defect hk heq hi ha.1
  · -- A magnitude tie gives identical adjacent labels by admissibility.
    let r : Label → Label → Prop := fun a b => a.magnitude < b.magnitude
    let _ : Trans r r r := ⟨Nat.lt_trans⟩
    have hchain : ¬ labels.IsChain r := fun hc => hs (List.isChain_iff_pairwise.mp hc)
    obtain ⟨k, hk, hnlt⟩ := List.exists_not_getElem_of_not_isChain hchain
    have hadj := List.pairwise_iff_getElem.mp hadm k (k + 1) (by omega) hk (by omega)
    have hm : labels[k].magnitude = labels[k + 1].magnitude :=
      Nat.le_antisymm hadj.1 (Nat.le_of_not_gt hnlt)
    have hsign := hadj.2 hm
    have heq : labels[k] = labels[k + 1] := Label.ext hm hsign
    have herase : labels.eraseIdx k = labels.eraseIdx (k + 1) := by
      simpa using map_erase_idx_eq_of_adjacent id hk heq
    refine ⟨k, hk, ?_, by rw [herase]⟩
    intro i hi
    obtain ⟨hi, ha⟩ := mem_successful_deletions.mp hi
    exact adjacent_sign_defect hk hsign hi ha.1

/-- In a defective admissible list, successful deletions are absent or form an adjacent pair. -/
theorem successful_deletions_eq_empty_or_pair {labels : List Label}
    (hadm : Admissible labels) (h : ¬ Alternating labels) :
    successfulDeletions labels = ∅ ∨
      ∃ k, k + 1 < labels.length ∧ successfulDeletions labels = {k, k + 1} := by
  obtain ⟨k, hk, hrestrict, hpair⟩ := defect_deletions hadm h
  by_cases hleft : PositivelyAlternating (labels.eraseIdx k)
  · right
    refine ⟨k, hk, Finset.ext fun i => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hrestrict i, ?_⟩
    rintro (rfl | rfl)
    · exact mem_successful_deletions.mpr ⟨by omega, hleft⟩
    · exact mem_successful_deletions.mpr ⟨hk, hpair.mp hleft⟩
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hsuccess := (mem_successful_deletions.mp hi).2
    rcases hrestrict i hi with rfl | rfl
    · exact hleft hsuccess
    · exact hleft (hpair.mpr hsuccess)

private theorem no_interior_deletion {labels : List Label} (h : Alternating labels)
    {j : Nat} (hj : j + 2 < labels.length) :
    ¬ Alternating (labels.eraseIdx (j + 1)) := by
  intro hdel
  have hfirst := List.isChain_iff_getElem.mp h.2 j (by omega)
  have hsecond := List.isChain_iff_getElem.mp h.2 (j + 1) hj
  have hlen := List.length_eraseIdx_of_lt (show j + 1 < labels.length by omega)
  have hp : j + 1 < (labels.eraseIdx (j + 1)).length := by omega
  have hafter := List.isChain_iff_getElem.mp hdel.2 j hp
  rw [List.getElem_eraseIdx_of_lt _ (show j < j + 1 by omega),
    List.getElem_eraseIdx_of_ge _ (Nat.le_refl (j + 1))] at hafter
  have hsame : labels[j].sign = labels[j + 2].sign := by
    revert hfirst hsecond
    cases labels[j].sign <;> cases labels[j + 1].sign <;> cases labels[j + 2].sign <;> decide
  exact hafter hsame

/-- An alternating list of length at least two has exactly one successful endpoint deletion. -/
theorem successful_deletion_count_eq_one {labels : List Label} (hlen : 2 ≤ labels.length)
    (h : Alternating labels) : successfulDeletionCount labels = 1 := by
  obtain _ | ⟨a, _ | ⟨b, tail⟩⟩ := labels
  · simp at hlen
  · simp at hlen
  let xs := a :: b :: tail
  let last := xs.length - 1
  have hlast : last + 1 = xs.length := by dsimp [last, xs]
  have hlastLt : last < xs.length := by omega
  have htailAlt : Alternating (b :: tail) := ⟨h.1.tail, h.2.tail⟩
  have hlastAlt : Alternating (xs.eraseIdx last) := by
    refine ⟨h.1.eraseIdx last, ?_⟩
    rw [List.eraseIdx_eq_dropLast hlast]
    exact h.2.dropLast
  have hhead : PositivelyAlternating (xs.eraseIdx 0) ↔ b.sign = true := by
    simp [PositivelyAlternating, htailAlt, xs]
  have hfinal : PositivelyAlternating (xs.eraseIdx last) ↔ a.sign = true := by
    have hstart : (xs.eraseIdx last).head? = some a := by
      rw [List.eraseIdx_eq_dropLast hlast, List.head?_dropLast]
      simp [xs]
    simp [PositivelyAlternating, hlastAlt, hstart]
  have hmem (i : Nat) : i ∈ successfulDeletions xs ↔
      (i = 0 ∧ b.sign = true) ∨ (i = last ∧ a.sign = true) := by
    rw [mem_successful_deletions]
    constructor
    · rintro ⟨hi, ha⟩
      by_cases hzero : i = 0
      · exact Or.inl ⟨hzero, hhead.mp (hzero ▸ ha)⟩
      by_cases hlast' : i = last
      · exact Or.inr ⟨hlast', hfinal.mp (hlast' ▸ ha)⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      exact False.elim (no_interior_deletion h (show j + 2 < xs.length by omega) ha.1)
    · rintro (⟨rfl, ha⟩ | ⟨rfl, ha⟩)
      · exact ⟨by omega, hhead.mpr ha⟩
      · exact ⟨hlastLt, hfinal.mpr ha⟩
  have hsign : a.sign ≠ b.sign := (List.isChain_cons_cons.mp h.2).1
  change (successfulDeletions xs).card = 1
  cases ha : a.sign with
  | false =>
    have hb : b.sign = true := by cases hb : b.sign <;> simp_all
    have hset : successfulDeletions xs = {0} := Finset.ext fun i => by simp [hmem, ha, hb]
    rw [hset, Finset.card_singleton]
  | true =>
    have hb : b.sign = false := by cases hb : b.sign <;> simp_all
    have hset : successfulDeletions xs = {last} := Finset.ext fun i => by simp [hmem, ha, hb]
    rw [hset, Finset.card_singleton]

/-- The finite Tucker deletion parity identity for every admissible list of length at least two. -/
theorem successful_deletion_count_odd_iff {labels : List Label} (hlen : 2 ≤ labels.length)
    (hadm : Admissible labels) : successfulDeletionCount labels % 2 = 1 ↔ Alternating labels := by
  by_cases h : Alternating labels
  · simp [h, successful_deletion_count_eq_one hlen h]
  · rcases successful_deletions_eq_empty_or_pair hadm h with hnone | ⟨k, _, hpair⟩
    · simp [successfulDeletionCount, hnone, h]
    · simp [successfulDeletionCount, hpair, Finset.card_pair (show k ≠ k + 1 by omega), h]

end SignedChainLabels
