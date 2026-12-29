/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherSideCardinalityTransfer
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherSideCardinalityTransfer
   mirror-E: none(waiver:side-cardinality-transfer)
   anchors: [mathlib/module/Mathlib.SetTheory.Cardinal.Finite]
   utility: none
   digest: Transport the four rooted side cardinalities from binary grammars. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherBinaryPositionGrammar
import D5.S3.Combinatorics.RotationAvoidance.ArcherBinaryRunCounts
import D5.S3.Combinatorics.RotationAvoidance.ArcherBinarySideEncoding
import D5.S3.Combinatorics.RotationAvoidance.ArcherBinaryValueGrammar
import D5.S3.Combinatorics.RotationAvoidance.ArcherCountAssembly
import D5.S3.Combinatorics.RotationAvoidance.ArcherValueBinaryCutoffs

/-! Restrict the two binary decoders by successor cutoffs and transport the grammar counts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArcherCircular1432

open ArcherBinaryRunCounts

private abbrev SideBits (m : ℕ) :=
  {color : Fin (m + 1) → Bool // color 0 = false ∧ Crosses color}

private theorem crosses_of_long_internal_run {m : ℕ} {color : Fin (m + 1) → Bool}
    (hrun : HasLongInternalRun color) : Crosses color := by
  obtain ⟨a, c, hgap, hsame, hinterior⟩ := hrun
  have hc := c.isLt
  have hbnd : a.val + 1 < m + 1 := by omega
  let b : Fin (m + 1) := ⟨a.val + 1, hbnd⟩
  have hab : a < b := Fin.lt_def.mpr (Nat.lt_succ_self a.val)
  have hbc : b < c := Fin.lt_def.mpr (by
    change a.val + 1 < c.val
    omega)
  have hb := hinterior b hab hbc
  by_cases ha : color a = false
  · have htrue : color b = true :=
      Bool.eq_true_of_ne_false (fun h => hb (h.trans ha.symm))
    exact ⟨b, c, hbc, htrue, hsame.symm.trans ha⟩
  · have ha' := Bool.eq_true_of_ne_false ha
    exact ⟨a, b, hab, ha', Bool.eq_false_of_ne_true (fun h => hb (h.trans ha'.symm))⟩

private def rootedReassociate {m : ℕ} [NeZero (m + 1)]
    (side cutoff : Equiv.Perm (Fin (m + 1)) → Prop) :
    {w : {w : Equiv.Perm (Fin (m + 1)) //
        w 0 = 0 ∧ w ≠ Equiv.refl (Fin (m + 1)) ∧ side w} // cutoff w.val} ≃
      {w : CountAssembly.RootedWord (m + 1) //
        w.val ≠ Equiv.refl (Fin (m + 1)) ∧ side w.val ∧ cutoff w.val} where
  toFun w := ⟨⟨w.val.val, w.val.property.1⟩, w.val.property.2.1, w.val.property.2.2, w.property⟩
  invFun w := ⟨⟨w.val.val, w.val.property, w.property.1, w.property.2.1⟩, w.property.2.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

private theorem card_rooted_side {m : ℕ} [NeZero (m + 1)]
    {side cutoff : Equiv.Perm (Fin (m + 1)) → Prop}
    (decode : SideBits m ≃ {w : Equiv.Perm (Fin (m + 1)) //
      w 0 = 0 ∧ w ≠ Equiv.refl (Fin (m + 1)) ∧ side w})
    {α : Type} {size : ℕ}
    (grammar : {b : SideBits m // cutoff (decode b).val} ≃ α)
    (hcard : Nat.card α = size) :
    Nat.card {w : CountAssembly.RootedWord (m + 1) //
      w.val ≠ Equiv.refl (Fin (m + 1)) ∧ side w.val ∧ cutoff w.val} = size := by
  let restricted := decode.subtypeEquiv
    (p := fun b => cutoff (decode b).val) (q := fun w => cutoff w.val) (fun _ => Iff.rfl)
  let rooted := restricted.trans (rootedReassociate side cutoff)
  exact (Nat.card_congr (rooted.symm.trans grammar)).trans hcard

private def crossingGrammarEquiv {m : ℕ}
    {keep grammar : (Fin (m + 1) → Bool) → Prop}
    (h : ∀ color, (color 0 = false ∧ Crosses color) ∧ keep color ↔ grammar color) :
    {b : SideBits m // keep b.val} ≃ {color : Fin (m + 1) → Bool // grammar color} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun color => color 0 = false ∧ Crosses color) keep).trans
    (Equiv.subtypeEquivRight h)

private theorem position_three_cutoff_iff {m : ℕ} (b : SideBits m) :
    AvoidsDecreasing (successorOfWord ((positionSideEquiv m) b).val) 3 ↔
      ¬ HasLongInternalRun b.val ∧ b.val (Fin.last m) = false := by
  have h := (pOrder_successor_cutoffs b.property.1 (pOrder_positionSideEquiv m b)).1
  simpa only [b.property.2, and_true, Bool.not_eq_true] using h

private theorem position_four_cutoff_iff {m : ℕ} (b : SideBits m) :
    ¬ AvoidsDecreasing (successorOfWord ((positionSideEquiv m) b).val) 4 ↔
      HasLongInternalRun b.val ∧ b.val (Fin.last m) = true := by
  classical
  have h := (pOrder_successor_cutoffs b.property.1 (pOrder_positionSideEquiv m b)).2
  simpa only [not_not] using not_congr h

private theorem end01_iff {m : ℕ} (color : Fin (m + 1) → Bool) :
    ((List.ofFn color).head? = some false ∧ (List.ofFn color).getLast? = some true) ↔
      color 0 = false ∧ color (Fin.last m) = true :=
  endpoints_iff (Nat.zero_lt_succ m) color

private theorem long_iff_not_exception {m : ℕ} {color : Fin (m + 1) → Bool}
    (hzero : color 0 = false) (hlast : color (Fin.last m) = true) :
    HasLongInternalRun color ↔ ¬ IsLengthFourException (List.ofFn color) := by
  classical
  have h := length_four_exception_grammar_iff color
  constructor
  · intro hrun hex
    exact (h.mp hex).2.2 hrun
  · intro hnot
    by_contra hrun
    apply hnot
    exact h.mpr ⟨hzero, hlast, hrun⟩

private def fourCandidateEquiv (m : ℕ) :
    {b : SideBits m // HasLongInternalRun b.val ∧ b.val (Fin.last m) = true} ≃
      {w : End01 (m + 1) // ¬ IsLengthFourException (List.ofFn w.val)} where
  toFun b :=
    ⟨⟨b.val.val, (end01_iff b.val.val).mpr ⟨b.val.property.1, b.property.2⟩⟩,
      (long_iff_not_exception b.val.property.1 b.property.2).mp b.property.1⟩
  invFun w := by
    have hend := (end01_iff w.val.val).mp w.val.property
    have hrun := (long_iff_not_exception hend.1 hend.2).mpr w.property
    exact ⟨⟨w.val.val, hend.1, crosses_of_long_internal_run hrun⟩, hrun, hend.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

private theorem value_four_cutoff_iff {m : ℕ} (b : SideBits m) :
    ¬ AvoidsDecreasing (successorOfWord ((valueSideEquiv m) b).val) 4 ↔
      HasLongInternalRun b.val ∧ b.val (Fin.last m) = true := by
  classical
  have h : ¬ AvoidsDecreasing (successorOfWord ((valueSideEquiv m) b).val) 4 ↔
      b.val (Fin.last m) = true ∧ (ValueLongLow b.val ∨ ValueLongHigh b.val) := by
    simpa only [not_not] using not_congr (avoidsDecreasing_four_valueSideEquiv_iff b)
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨hlast, hrun⟩
    exact ⟨(length_four_value_long_iff b.property.1 hlast).mp hrun, hlast⟩
  · rintro ⟨hrun, hlast⟩
    exact ⟨hlast, (length_four_value_long_iff b.property.1 hlast).mpr hrun⟩

private theorem position_side_three_cardinality (m : ℕ) [NeZero (m + 1)] :
    Nat.card {w : CountAssembly.RootedWord (m + 1) //
      w.val ≠ Equiv.refl (Fin (m + 1)) ∧ TwoIncreasingPositionBlocks w.val ∧
      AvoidsDecreasing (successorOfWord w.val) 3} = ((m + 1) - 1) ^ 2 / 4 := by
  refine card_rooted_side (side := fun w => TwoIncreasingPositionBlocks w)
    (cutoff := fun w => AvoidsDecreasing (successorOfWord w) 3)
    (positionSideEquiv m) ?_ (card_position_length_three (m + 1))
  refine (Equiv.subtypeEquivRight position_three_cutoff_iff).trans
    (crossingGrammarEquiv (m := m)
      (keep := fun color => ¬ HasLongInternalRun color ∧ color (Fin.last m) = false)
      (grammar := fun color => IsPositionLengthThree (List.ofFn color)) ?_)
  intro color
  simpa only [and_assoc] using (position_three_grammar_iff color).symm

private theorem value_side_three_cardinality (m : ℕ) [NeZero (m + 1)] :
    Nat.card {w : CountAssembly.RootedWord (m + 1) //
      w.val ≠ Equiv.refl (Fin (m + 1)) ∧ ShufflesIncreasingValueIntervals w.val ∧
      AvoidsDecreasing (successorOfWord w.val) 3} = ((m + 1) - 1) ^ 2 / 4 := by
  refine card_rooted_side (side := fun w => ShufflesIncreasingValueIntervals w)
    (cutoff := fun w => AvoidsDecreasing (successorOfWord w) 3)
    (valueSideEquiv m) ?_ (card_value_length_three (m + 1))
  refine (Equiv.subtypeEquivRight avoidsDecreasing_three_valueSideEquiv_iff).trans
    (crossingGrammarEquiv (m := m)
      (keep := fun color => ¬ ValueLongLow color ∧ ¬ ValueLongHigh color ∧
        color (Fin.last m) = false)
      (grammar := fun color => IsValueLengthThree (List.ofFn color)) ?_)
  intro color
  constructor
  · rintro ⟨⟨hzero, hcross⟩, hlow, hhigh, hlast⟩
    exact (value_three_grammar_iff color).mpr ⟨hzero, hcross, hlast, hlow, hhigh⟩
  · intro h
    obtain ⟨hzero, hcross, hlast, hlow, hhigh⟩ := (value_three_grammar_iff color).mp h
    exact ⟨⟨hzero, hcross⟩, hlow, hhigh, hlast⟩

private theorem position_side_four_cardinality (m : ℕ) [NeZero (m + 1)] (hm : 3 ≤ m + 1) :
    Nat.card {w : CountAssembly.RootedWord (m + 1) //
      w.val ≠ Equiv.refl (Fin (m + 1)) ∧ TwoIncreasingPositionBlocks w.val ∧
      ¬ AvoidsDecreasing (successorOfWord w.val) 4} =
      2 ^ (m + 1 - 2) - (m + 1) ^ 2 / 4 :=
  card_rooted_side (side := fun w => TwoIncreasingPositionBlocks w)
    (cutoff := fun w => ¬ AvoidsDecreasing (successorOfWord w) 4)
    (positionSideEquiv m)
    ((Equiv.subtypeEquivRight position_four_cutoff_iff).trans (fourCandidateEquiv m))
    (card_length_four_candidates (m + 1) (by omega))

private theorem value_side_four_cardinality (m : ℕ) [NeZero (m + 1)] (hm : 3 ≤ m + 1) :
    Nat.card {w : CountAssembly.RootedWord (m + 1) //
      w.val ≠ Equiv.refl (Fin (m + 1)) ∧ ShufflesIncreasingValueIntervals w.val ∧
      ¬ AvoidsDecreasing (successorOfWord w.val) 4} =
      2 ^ (m + 1 - 2) - (m + 1) ^ 2 / 4 :=
  card_rooted_side (side := fun w => ShufflesIncreasingValueIntervals w)
    (cutoff := fun w => ¬ AvoidsDecreasing (successorOfWord w) 4)
    (valueSideEquiv m)
    ((Equiv.subtypeEquivRight value_four_cutoff_iff).trans (fourCandidateEquiv m))
    (card_length_four_candidates (m + 1) (by omega))

/-- The circular `1432` count has the stated closed form for all positive lengths and cutoffs. -/
theorem wishpool_target : ArcherCircular1432.enumerationStatement := by
  apply CountAssembly.wishpool_target_of_side_counts
  · intro n _
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact position_side_three_cardinality m
  · intro n _
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact value_side_three_cardinality m
  · intro n _ hn
    cases n with
    | zero => omega
    | succ m => exact position_side_four_cardinality m hn
  · intro n _ hn
    cases n with
    | zero => omega
    | succ m => exact value_side_four_cardinality m hn

end ArcherCircular1432
