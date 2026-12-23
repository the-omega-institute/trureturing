/- GID: D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Partitions/LiCompositionModeRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.claim; result=D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.result; claim=D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.claim
   digest: A first-part recurrence certifies Li's fixed-length composition mode counterexample. -/

import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.SetTheory.Cardinal.Finite

namespace D5.S3.Combinatorics.Partitions.LiCompositionModeRefutation

/-- The largest part of an ordered composition, with value zero on the empty composition. -/
def largestPart {total : ℕ} (composition : Composition total) : ℕ :=
  composition.blocks.foldr max 0

/-- The number of actual ordered positive compositions with the given length, sum and maximum. -/
noncomputable def count (length total maximum : ℕ) : ℕ :=
  Nat.card {composition : Composition total //
    composition.length = length ∧ largestPart composition = maximum}

/-- Li's two-position maximum assertion for c = 1 and every n > 2. -/
def claim : Prop :=
  ∀ n : ℕ, 2 < n → ∃ q : ℕ, 0 < q ∧
    (q = n.log2 ∨ q = n.log2 + 1) ∧
    ∀ r : ℕ, 0 < r → count n (2 * n) r ≤ count n (2 * n) q

private abbrev Capped (length total bound : ℕ) :=
  {composition : Composition total //
    composition.length = length ∧ largestPart composition ≤ bound}

private theorem capped_zero (total bound : ℕ) :
    Nat.card (Capped 0 total bound) = if total = 0 then 1 else 0 := by
  by_cases ht : total = 0
  · subst total
    simp only [ite_true]
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨⟨[], by simp, rfl⟩, rfl, Nat.zero_le _⟩, fun composition => ?_⟩
    apply Subtype.ext
    apply Composition.ext
    exact List.eq_nil_of_length_eq_zero composition.property.1
  · have : IsEmpty (Capped 0 total bound) :=
      ⟨fun composition => ht
        ((Composition.length_eq_zero composition.val).mp composition.property.1)⟩
    simp [ht]

private def splitHead {length total bound : ℕ} (composition : Capped (length + 1) total bound) :
    Σ i : Fin (min total bound), Capped length (total - (i.val + 1)) bound := by
  obtain ⟨⟨parts, positive, sum_eq⟩, length_eq, cap⟩ := composition
  cases parts with
  | nil => simp [Composition.length] at length_eq
  | cons head tail =>
    have head_pos : 0 < head := positive (by simp)
    have head_le_sum : head ≤ total := by simp only [List.sum_cons] at sum_eq; omega
    have head_tail_cap : head ≤ bound ∧ tail.foldr max 0 ≤ bound := by
      simpa [largestPart, max_le_iff] using cap
    have head_index : head - 1 + 1 = head := by omega
    refine ⟨⟨head - 1, lt_min (by omega) (by have := head_tail_cap.1; omega)⟩, ?_⟩
    refine ⟨⟨tail, fun member => positive (by simp [member]), ?_⟩, ?_, head_tail_cap.2⟩
    · simp only [List.sum_cons] at sum_eq
      rw [head_index]
      omega
    · simpa [Composition.length] using length_eq

private def joinHead {length total bound : ℕ}
    (parts : Σ i : Fin (min total bound), Capped length (total - (i.val + 1)) bound) :
    Capped (length + 1) total bound := by
  obtain ⟨i, tail, length_eq, cap⟩ := parts
  have head_le_sum : i.val + 1 ≤ total := (Nat.le_min.mp (Nat.succ_le_of_lt i.isLt)).1
  have head_le_cap : i.val + 1 ≤ bound := (Nat.le_min.mp (Nat.succ_le_of_lt i.isLt)).2
  refine ⟨⟨(i.val + 1) :: tail.blocks, ?_, ?_⟩, ?_, ?_⟩
  · intro x member
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.succ_pos _
    · exact tail.blocks_pos member
  · simp [Nat.add_sub_of_le head_le_sum]
  · simpa [Composition.length] using congrArg Nat.succ length_eq
  · exact max_le head_le_cap cap

private def headEquiv (length total bound : ℕ) :
    Capped (length + 1) total bound ≃
      Σ i : Fin (min total bound), Capped length (total - (i.val + 1)) bound where
  toFun := splitHead
  invFun := joinHead
  left_inv := by
    rintro ⟨⟨parts, positive, sum_eq⟩, length_eq, cap⟩
    cases parts with
    | nil => simp [Composition.length] at length_eq
    | cons head tail =>
      apply Subtype.ext
      apply Composition.ext
      change (head - 1 + 1) :: tail = head :: tail
      rw [Nat.sub_add_cancel (positive (by simp))]
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨⟨tail, positive, sum_eq⟩, length_eq, cap⟩⟩
    rfl

private theorem capped_succ (length total bound : ℕ) :
    Nat.card (Capped (length + 1) total bound) =
      ∑ i : Fin (min total bound), Nat.card (Capped length (total - (i.val + 1)) bound) := by
  rw [Nat.card_congr (headEquiv length total bound), Nat.card_sigma]

/-- The row for the given length stores counts for all sums from zero through total. -/
private def cappedRow (total bound : ℕ) : ℕ → Vector ℕ (total + 1)
  | 0 => Vector.ofFn fun s => if s.val = 0 then 1 else 0
  | length + 1 =>
    let previous := cappedRow total bound length
    Vector.ofFn fun s =>
      ∑ i : Fin (min s.val bound), previous[s.val - (i.val + 1)]'(by have := s.isLt; omega)

private theorem cappedRow_correct (total bound length : ℕ) (sum : Fin (total + 1)) :
    (cappedRow total bound length)[sum.val] = Nat.card (Capped length sum.val bound) := by
  induction length generalizing sum with
  | zero =>
    rw [capped_zero]
    simp only [cappedRow, Vector.getElem_ofFn]
  | succ length ih =>
    rw [capped_succ]
    simp only [cappedRow, Vector.getElem_ofFn]
    exact Finset.sum_congr rfl fun i _ =>
      ih ⟨sum.val - (i.val + 1), by have := sum.isLt; omega⟩

private def capCount (length total bound : ℕ) : ℕ :=
  (cappedRow total bound length)[total]

private theorem capCount_correct (length total bound : ℕ) :
    capCount length total bound = Nat.card (Capped length total bound) :=
  cappedRow_correct total bound length ⟨total, Nat.lt_succ_self _⟩

private theorem cap_split (length total bound : ℕ) :
    Nat.card (Capped length total (bound + 1)) =
      Nat.card (Capped length total bound) + count length total (bound + 1) := by
  classical
  let capped := Capped length total (bound + 1)
  let p : capped → Prop := fun c => largestPart c.val ≤ bound
  let small : {c : capped // p c} ≃ Capped length total bound :=
    { toFun := fun c => ⟨c.val.val, c.val.property.1, c.property⟩
      invFun := fun c => ⟨⟨c.val, c.property.1, Nat.le_succ_of_le c.property.2⟩, c.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let exactMax : {c : capped // ¬ p c} ≃
      {c : Composition total // c.length = length ∧ largestPart c = bound + 1} :=
    { toFun := fun c =>
        ⟨c.val.val, c.val.property.1, by
          have upper := c.val.property.2
          have lower : ¬ largestPart c.val.val ≤ bound := c.property
          omega⟩
      invFun := fun c => ⟨⟨c.val, c.property.1, Nat.le_of_eq c.property.2⟩,
        by change ¬ largestPart c.val ≤ bound; rw [c.property.2]; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card capped = Nat.card (Capped length total bound) + _
  rw [← Nat.card_congr (Equiv.sumCompl p), Nat.card_sum, Nat.card_congr small,
    Nat.card_congr exactMax]
  rfl

private def countDP (length total : ℕ) : ℕ → ℕ
  | 0 => capCount length total 0
  | bound + 1 => capCount length total (bound + 1) - capCount length total bound

private theorem countDP_correct (length total maximum : ℕ) :
    countDP length total maximum = count length total maximum := by
  cases maximum with
  | zero =>
    rw [countDP, capCount_correct]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_congr_right fun _ => Nat.le_zero)
  | succ bound =>
    rw [countDP, capCount_correct, capCount_correct, cap_split, Nat.add_sub_cancel_left]

private theorem counts_at_three :
    count 3 6 1 = 0 ∧ count 3 6 2 = 1 ∧ count 3 6 3 = 6 := by
  simp only [← countDP_correct]
  decide

/-- The fixed-length two-position maximum assertion fails already at n = 3. -/
theorem result : ¬ claim := by
  intro universal
  obtain ⟨q, _, location, maximal⟩ := universal 3 (by decide)
  have log_three : Nat.log2 3 = 1 := by decide
  rw [log_three] at location
  have comparison := maximal 3 (by decide)
  obtain ⟨one, two, three⟩ := counts_at_three
  rcases location with rfl | rfl
  · rw [one, three] at comparison
    omega
  · change count 3 6 3 ≤ count 3 6 2 at comparison
    rw [two, three] at comparison
    omega

end D5.S3.Combinatorics.Partitions.LiCompositionModeRefutation
