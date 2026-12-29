/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification
   mirror-E: none(waiver:inversion-cut-classification)
   anchors: [mathlib/module/Mathlib.Data.Finset.Max]
   utility: none
   digest: Avoidance of 321 and 2143 forces all inversions across one position cut or one value cut. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherRootedCycleBridge
import Mathlib.Data.Finset.Max

/-! Inversion neighborhoods of 321/2143 avoiders and their two increasing decompositions. -/

set_option autoImplicit false

namespace ArcherCircular1432

section LinearOrders

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {w : α → β}

/-- An inversion points from its earlier, larger entry to its later, smaller entry. -/
def WordInversion (w : α → β) (a b : α) : Prop := a < b ∧ w b < w a

/-- Positions at the larger ends of inversions. -/
def upperInversionEndpoints (w : α → β) : Set α := {a | ∃ b, WordInversion w a b}

/-- Positions at the smaller ends of inversions. -/
def lowerInversionEndpoints (w : α → β) : Set α := {b | ∃ a, WordInversion w a b}

/-- The lower neighbors of the upper endpoint `a` in the inversion graph. -/
def inversionNeighborhood (w : α → β) (a : α) : Set α := {b | WordInversion w a b}

/-- There is no decreasing triple in increasing position order. -/
def WordAvoids321 (w : α → β) : Prop :=
  ∀ a b c, a < b → b < c → ¬ (w c < w b ∧ w b < w a)

/-- There are no two inversions in disjoint position intervals with both values of the first
below both values of the second. -/
def WordAvoids2143 (w : α → β) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → ¬ (w b < w a ∧ w a < w d ∧ w d < w c)

/-- A position at both ends of inversions would be the middle of a decreasing triple. -/
theorem inversionEndpoints_disjoint (h321 : WordAvoids321 w) :
    Disjoint (upperInversionEndpoints w) (lowerInversionEndpoints w) := by
  refine Set.disjoint_left.mpr ?_
  rintro b ⟨c, hbc⟩ ⟨a, hab⟩
  exact h321 a b c hab.1 hbc.1 ⟨hbc.2, hab.2⟩

private theorem value_lt_of_not_inversion (hw : Function.Injective w) {a b : α}
    (hab : a < b) (h : ¬ WordInversion w a b) : w a < w b :=
  lt_of_le_of_ne (le_of_not_gt (fun hv => h ⟨hab, hv⟩)) (fun he => hab.ne (hw he))

/-- The larger ends of inversions form an increasing subsequence. -/
theorem strictMonoOn_upperInversionEndpoints (hw : Function.Injective w) (h321 : WordAvoids321 w) :
    StrictMonoOn w (upperInversionEndpoints w) := by
  intro a _ b hb hab
  apply value_lt_of_not_inversion hw hab
  intro h
  exact Set.disjoint_left.mp (inversionEndpoints_disjoint h321) hb ⟨a, h⟩

/-- The smaller ends of inversions form an increasing subsequence. -/
theorem strictMonoOn_lowerInversionEndpoints (hw : Function.Injective w) (h321 : WordAvoids321 w) :
    StrictMonoOn w (lowerInversionEndpoints w) := by
  intro a ha b _ hab
  apply value_lt_of_not_inversion hw hab
  intro h
  exact Set.disjoint_left.mp (inversionEndpoints_disjoint h321) ⟨b, h⟩ ha

/-- Incomparable neighborhoods give a 2143 pattern, with one exclusive lower neighbor
for each of the two upper endpoints. -/
theorem inversionNeighborhoods_comparable (hw : Function.Injective w) (h321 : WordAvoids321 w)
    (h2143 : WordAvoids2143 w) (a c : α) :
    inversionNeighborhood w a ⊆ inversionNeighborhood w c ∨
      inversionNeighborhood w c ⊆ inversionNeighborhood w a := by
  have forbidden {i k : α} (hik : i < k)
      (hi : ¬ inversionNeighborhood w i ⊆ inversionNeighborhood w k)
      (hk : ¬ inversionNeighborhood w k ⊆ inversionNeighborhood w i) : False := by
    obtain ⟨j, hij, hkj⟩ := Set.not_subset.mp hi
    obtain ⟨l, hkl, hil⟩ := Set.not_subset.mp hk
    have hu := strictMonoOn_upperInversionEndpoints hw h321 ⟨j, hij⟩ ⟨l, hkl⟩ hik
    have hjkVal := hij.2.trans hu
    have hjk : j < k := by
      apply lt_of_le_of_ne (le_of_not_gt fun h => hkj ⟨h, hjkVal⟩)
      intro he
      exact hjkVal.ne (congrArg w he)
    have hilVal := value_lt_of_not_inversion hw (hik.trans hkl.1) hil
    exact h2143 i j k l hij.1 hjk hkl.1 ⟨hij.2, hilVal, hkl.2⟩
  rcases lt_trichotomy a c with hac | rfl | hca
  · by_cases h : inversionNeighborhood w a ⊆ inversionNeighborhood w c
    · exact Or.inl h
    · exact Or.inr (by_contradiction (forbidden hac h))
  · exact Or.inl (fun _ h => h)
  · by_cases h : inversionNeighborhood w c ⊆ inversionNeighborhood w a
    · exact Or.inr h
    · exact Or.inl (by_contradiction (forbidden hca h))

/-- All inversions cross a single position cut or all cross a single value cut.
If neither kind of cut exists, the first and last upper endpoints have incomparable
neighborhoods, witnessed by the first and last lower endpoints. -/
theorem inversion_cut_of_avoids321_2143 [Fintype α] (hw : Function.Injective w)
    (h321 : WordAvoids321 w) (h2143 : WordAvoids2143 w)
    (hinv : ∃ a b, WordInversion w a b) :
    (∃ cut : α, ∀ ⦃a b⦄, WordInversion w a b → a < cut ∧ cut ≤ b) ∨
      (∃ cut : β, ∀ ⦃a b⦄, WordInversion w a b → w b < cut ∧ cut ≤ w a) := by
  classical
  let upper := Finset.univ.filter (· ∈ upperInversionEndpoints w)
  let lower := Finset.univ.filter (· ∈ lowerInversionEndpoints w)
  have mem_upper {a : α} : a ∈ upper ↔ a ∈ upperInversionEndpoints w := by simp [upper]
  have mem_lower {b : α} : b ∈ lower ↔ b ∈ lowerInversionEndpoints w := by simp [lower]
  obtain ⟨a, b, hab⟩ := hinv
  have upperNonempty : upper.Nonempty := ⟨a, mem_upper.mpr ⟨b, hab⟩⟩
  have lowerNonempty : lower.Nonempty := ⟨b, mem_lower.mpr ⟨a, hab⟩⟩
  let firstUpper := upper.min' upperNonempty
  let lastUpper := upper.max' upperNonempty
  let firstLower := lower.min' lowerNonempty
  let lastLower := lower.max' lowerNonempty
  have firstUpper_mem := mem_upper.mp (Finset.min'_mem upper upperNonempty)
  have lastUpper_mem := mem_upper.mp (Finset.max'_mem upper upperNonempty)
  have firstLower_mem := mem_lower.mp (Finset.min'_mem lower lowerNonempty)
  have lastLower_mem := mem_lower.mp (Finset.max'_mem lower lowerNonempty)
  have upperMono := (strictMonoOn_upperInversionEndpoints hw h321).monotoneOn
  have lowerMono := (strictMonoOn_lowerInversionEndpoints hw h321).monotoneOn
  by_cases hpos : lastUpper < firstLower
  · refine Or.inl ⟨firstLower, fun i j hij => ⟨?_, ?_⟩⟩
    · exact (Finset.le_max' upper i (mem_upper.mpr ⟨j, hij⟩)).trans_lt hpos
    · exact Finset.min'_le lower j (mem_lower.mpr ⟨i, hij⟩)
  by_cases hval : w lastLower < w firstUpper
  · refine Or.inr ⟨w firstUpper, fun i j hij => ⟨?_, ?_⟩⟩
    · exact (lowerMono ⟨i, hij⟩ lastLower_mem
        (Finset.le_max' lower j (mem_lower.mpr ⟨i, hij⟩))).trans_lt hval
    · exact upperMono firstUpper_mem ⟨j, hij⟩ (Finset.min'_le upper i (mem_upper.mpr ⟨j, hij⟩))
  obtain ⟨i, hi⟩ := firstLower_mem
  obtain ⟨j, hj⟩ := firstUpper_mem
  have hfirst : firstLower ∈ inversionNeighborhood w firstUpper :=
    ⟨(Finset.min'_le upper i (mem_upper.mpr ⟨firstLower, hi⟩)).trans_lt hi.1,
      (lowerMono ⟨i, hi⟩ ⟨firstUpper, hj⟩
        (Finset.min'_le lower j (mem_lower.mpr ⟨firstUpper, hj⟩))).trans_lt hj.2⟩
  obtain ⟨k, hk⟩ := lastLower_mem
  obtain ⟨l, hl⟩ := lastUpper_mem
  have hlast : lastLower ∈ inversionNeighborhood w lastUpper :=
    ⟨hl.1.trans_le (Finset.le_max' lower l (mem_lower.mpr ⟨lastUpper, hl⟩)),
      hk.2.trans_le (upperMono ⟨lastLower, hk⟩ ⟨l, hl⟩
        (Finset.le_max' upper k (mem_upper.mpr ⟨lastLower, hk⟩)))⟩
  rcases inversionNeighborhoods_comparable hw h321 h2143 firstUpper lastUpper with h | h
  · exact (hpos (h hfirst).1).elim
  · exact (hval (h hlast).2).elim

end LinearOrders

section FinWords

variable {n : ℕ} {w : Fin n → Fin n}

/-- The word consists of two increasing blocks cut at a position. Either block may be empty. -/
def TwoIncreasingPositionBlocks (w : Fin n → Fin n) : Prop :=
  ∃ cut : ℕ, cut ≤ n ∧ StrictMonoOn w {i | i.val < cut} ∧ StrictMonoOn w {i | cut ≤ i.val}

/-- The word interleaves the increasing lists of values below and above a single cut.
For a permutation, these lists are the two full consecutive value intervals. -/
def ShufflesIncreasingValueIntervals (w : Fin n → Fin n) : Prop :=
  ∃ cut : ℕ, cut ≤ n ∧
    StrictMonoOn w {i | (w i).val < cut} ∧ StrictMonoOn w {i | cut ≤ (w i).val}

theorem twoIncreasingPositionBlocks_iff_inversion_cut (hw : Function.Injective w) :
    TwoIncreasingPositionBlocks w ↔
      ∃ cut : ℕ, cut ≤ n ∧ ∀ ⦃a b⦄, WordInversion w a b → a.val < cut ∧ cut ≤ b.val := by
  constructor
  · rintro ⟨cut, hcut, hbefore, hafter⟩
    refine ⟨cut, hcut, fun a b hab => ⟨?_, ?_⟩⟩
    · exact lt_of_not_ge (fun ha =>
        hab.2.not_gt (hafter ha (ha.trans (Fin.le_def.mp hab.1.le)) hab.1))
    · exact le_of_not_gt (fun hb =>
        hab.2.not_gt (hbefore ((Fin.lt_def.mp hab.1).trans hb) hb hab.1))
  · rintro ⟨cut, hcut, hcross⟩
    refine ⟨cut, hcut, ?_, ?_⟩
    · intro a _ b hb hab
      exact value_lt_of_not_inversion hw hab fun hi => (hcross hi).2.not_gt hb
    · intro a ha b _ hab
      exact value_lt_of_not_inversion hw hab fun hi => (hcross hi).1.not_ge ha

theorem shufflesIncreasingValueIntervals_iff_inversion_cut (hw : Function.Injective w) :
    ShufflesIncreasingValueIntervals w ↔
      ∃ cut : ℕ, cut ≤ n ∧
        ∀ ⦃a b⦄, WordInversion w a b → (w b).val < cut ∧ cut ≤ (w a).val := by
  constructor
  · rintro ⟨cut, hcut, hbelow, habove⟩
    refine ⟨cut, hcut, fun a b hab => ⟨?_, ?_⟩⟩
    · exact lt_of_not_ge (fun hb =>
        hab.2.not_gt (habove (hb.trans (Fin.le_def.mp hab.2.le)) hb hab.1))
    · exact le_of_not_gt (fun ha =>
        hab.2.not_gt (hbelow ha ((Fin.lt_def.mp hab.2).trans ha) hab.1))
  · rintro ⟨cut, hcut, hcross⟩
    refine ⟨cut, hcut, ?_, ?_⟩
    · intro a ha b _ hab
      exact value_lt_of_not_inversion hw hab fun hi => (hcross hi).2.not_gt ha
    · intro a _ b hb hab
      exact value_lt_of_not_inversion hw hab fun hi => (hcross hi).1.not_ge hb

/-- A 321/2143 avoider is exactly a word with two increasing consecutive position blocks or
a shuffle of two increasing consecutive value intervals. -/
theorem avoids321_2143_iff_positionBlocks_or_valueShuffle (hw : Function.Injective w) :
    WordAvoids321 w ∧ WordAvoids2143 w ↔
      TwoIncreasingPositionBlocks w ∨ ShufflesIncreasingValueIntervals w := by
  rw [twoIncreasingPositionBlocks_iff_inversion_cut hw,
    shufflesIncreasingValueIntervals_iff_inversion_cut hw]
  constructor
  · rintro ⟨h321, h2143⟩
    by_cases hinv : ∃ a b, WordInversion w a b
    · rcases inversion_cut_of_avoids321_2143 hw h321 h2143 hinv with ⟨cut, hcut⟩ | ⟨cut, hcut⟩
      · exact Or.inl ⟨cut.val, cut.isLt.le, fun _ _ h =>
          ⟨Fin.lt_def.mp (hcut h).1, Fin.le_def.mp (hcut h).2⟩⟩
      · exact Or.inr ⟨cut.val, cut.isLt.le, fun _ _ h =>
          ⟨Fin.lt_def.mp (hcut h).1, Fin.le_def.mp (hcut h).2⟩⟩
    · exact Or.inl ⟨n, le_rfl, fun a b hab => (hinv ⟨a, b, hab⟩).elim⟩
  · rintro (⟨cut, _, hcut⟩ | ⟨cut, _, hcut⟩)
    · constructor
      · intro a b c hab hbc ⟨hcb, hba⟩
        exact (hcut (show WordInversion w b c from ⟨hbc, hcb⟩)).1.not_ge
          (hcut (show WordInversion w a b from ⟨hab, hba⟩)).2
      · intro a b c d hab hbc hcd ⟨hba, _, hdc⟩
        exact (hcut (show WordInversion w c d from ⟨hcd, hdc⟩)).1.not_ge
          ((hcut (show WordInversion w a b from ⟨hab, hba⟩)).2.trans (Fin.le_def.mp hbc.le))
    · constructor
      · intro a b c hab hbc ⟨hcb, hba⟩
        exact (hcut (show WordInversion w a b from ⟨hab, hba⟩)).1.not_ge
          (hcut (show WordInversion w b c from ⟨hbc, hcb⟩)).2
      · intro a b c d hab _ hcd ⟨hba, had, hdc⟩
        exact (hcut (show WordInversion w c d from ⟨hcd, hdc⟩)).1.not_ge
          ((hcut (show WordInversion w a b from ⟨hab, hba⟩)).2.trans (Fin.le_def.mp had.le))

/-- In a word rooted at its minimum, it suffices to test the positive positions for both patterns. -/
theorem minimum_rooted_avoids321_2143_iff_positionBlocks_or_valueShuffle [NeZero n]
    (hw : Function.Injective w) (hroot : w 0 = 0) :
    ((∀ a b c : Fin n, 0 < a → a < b → b < c → ¬ (w c < w b ∧ w b < w a)) ∧
      (∀ a b c d : Fin n, 0 < a → a < b → b < c → c < d →
        ¬ (w b < w a ∧ w a < w d ∧ w d < w c))) ↔
      TwoIncreasingPositionBlocks w ∨ ShufflesIncreasingValueIntervals w := by
  rw [← avoids321_2143_iff_positionBlocks_or_valueShuffle hw]
  have positive_of_value_lt {a b : Fin n} (h : w b < w a) : 0 < a := by
    apply Fin.pos_iff_ne_zero.mpr
    rintro rfl
    rw [hroot] at h
    exact Fin.not_lt_zero _ h
  constructor
  · rintro ⟨h321, h2143⟩
    constructor
    · intro a b c hab hbc hbad
      exact h321 a b c (positive_of_value_lt hbad.2) hab hbc hbad
    · intro a b c d hab hbc hcd hbad
      exact h2143 a b c d (positive_of_value_lt hbad.1) hab hbc hcd hbad
  · rintro ⟨h321, h2143⟩
    exact ⟨fun a b c _ => h321 a b c, fun a b c d _ => h2143 a b c d⟩

/-- The two decompositions characterize the rotation-avoidance condition in the target. -/
theorem avoids1432_iff_minimum_rooted_positionBlocks_or_valueShuffle [NeZero n]
    {π : Equiv.Perm (Fin n)} (hπ : IsSingleCycle π) :
    Avoids1432InEveryRotation π ↔
      TwoIncreasingPositionBlocks (cycleWord π 0) ∨
        ShufflesIncreasingValueIntervals (cycleWord π 0) :=
  (avoids1432_iff_minimum_rooted_avoids321_2143 hπ).trans
    (minimum_rooted_avoids321_2143_iff_positionBlocks_or_valueShuffle
      (cycleWord_bijective hπ 0).injective (cycleWord_zero π 0))

end FinWords

end ArcherCircular1432
