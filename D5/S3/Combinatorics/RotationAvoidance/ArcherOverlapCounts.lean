/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts
   mirror-E: none(waiver:overlap-counts)
   anchors: [mathlib/module/Mathlib.Order.Fin.Basic]
   utility: none
   digest: Swap cuts and decreasing-pattern counts for the rooted nonidentity overlap. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherBlockOverlap
import D5.S3.Combinatorics.RotationAvoidance.ArcherOverlapCutCounts
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArcherCircular1432.OverlapCutCounts

/-- Rooted words in both increasing classes, excluding the identity word. -/
abbrev RootedNonidentityOverlap (n : ℕ) [NeZero n] :=
  {w : {w : Equiv.Perm (Fin n) // w 0 = 0} // w.val ≠ Equiv.refl (Fin n) ∧
    TwoIncreasingPositionBlocks w.val ∧ ShufflesIncreasingValueIntervals w.val}

variable {n : ℕ}

private def swapCuts (t : CutTriple n) : AdjacentIntervalSwapCuts n where
  first := cut t 0
  middle := cut t 1
  last := cut t 2
  first_lt_middle :=
    Nat.succ_lt_succ (Fin.lt_def.mp (t.strictMono (show (0 : Fin 3) < 1 by decide)))
  middle_lt_last :=
    Nat.succ_lt_succ (Fin.lt_def.mp (t.strictMono (show (1 : Fin 3) < 2 by decide)))
  last_le_size := Nat.succ_le_of_lt (t 2).isLt

/-- The first inversion source and the extreme inversion targets recover the
first cut, the position cut and the last cut. These determine the middle cut. -/
private theorem swap_eq_of_word_eq {s t : AdjacentIntervalSwapCuts n} (h : s.word = t.word) :
    s = t := by
  have bounds {a b : AdjacentIntervalSwapCuts n} (hab : a.word = b.word) :
      b.first ≤ a.first ∧ b.positionCut ≤ a.positionCut ∧ a.last ≤ b.last := by
    have hfirst := a.first_lt_middle
    have hmiddle := a.middle_lt_last
    have hlast := a.last_le_size
    have hp : a.first < a.positionCut ∧ a.positionCut < a.last := by
      unfold AdjacentIntervalSwapCuts.positionCut
      omega
    have hk : a.positionCut ≤ a.last - 1 ∧ a.last - 1 < a.last := by omega
    let i : Fin n := ⟨a.first, by omega⟩
    let j : Fin n := ⟨a.positionCut, by omega⟩
    let k : Fin n := ⟨a.last - 1, by omega⟩
    have hij := (a.word_inversion_iff i j).mpr ⟨le_rfl, hp.1, le_rfl, hp.2⟩
    have hik := (a.word_inversion_iff i k).mpr ⟨le_rfl, hp.1, hk⟩
    rw [hab] at hij hik
    have hj := (b.word_inversion_iff i j).mp hij
    have hk' : a.last - 1 < b.last := ((b.word_inversion_iff i k).mp hik).2.2.2
    exact ⟨hj.1, hj.2.2.1, by omega⟩
  obtain ⟨hsfirst, hspos, hslast⟩ := bounds h
  obtain ⟨htfirst, htpos, htlast⟩ := bounds h.symm
  have hs' := s.middle_lt_last
  have ht' := t.middle_lt_last
  unfold AdjacentIntervalSwapCuts.positionCut at hspos htpos
  apply AdjacentIntervalSwapCuts.ext <;> omega

private def overlapWord [NeZero n] (t : CutTriple n) : RootedNonidentityOverlap n :=
  ⟨⟨(swapCuts t).word, (swapCuts t).word_zero_iff.mpr (Nat.succ_pos _)⟩,
    (nonidentity_overlap_iff_unique_swap (swapCuts t).word).mpr
      ⟨swapCuts t, rfl, fun _ h => swap_eq_of_word_eq h⟩⟩

/-- Add one to each embedding entry to obtain the three swap cuts. Rooting at
zero ensures that the first cut is positive, so all three can be shifted back. -/
noncomputable def rootedOverlapEquiv (n : ℕ) [NeZero n] :
    CutTriple n ≃ RootedNonidentityOverlap n := by
  refine Equiv.ofBijective overlapWord ⟨?_, ?_⟩
  · intro t u h
    have hw : (swapCuts t).word = (swapCuts u).word :=
      congrArg (fun w : RootedNonidentityOverlap n => w.val.val) h
    have hs := swap_eq_of_word_eq hw
    have hcut (i : Fin 3) : cut t i = cut u i := by
      fin_cases i
      · exact congrArg AdjacentIntervalSwapCuts.first hs
      · exact congrArg AdjacentIntervalSwapCuts.middle hs
      · exact congrArg AdjacentIntervalSwapCuts.last hs
    apply DFunLike.ext
    intro i
    exact Fin.ext (Nat.succ.inj (hcut i))
  · intro w
    obtain ⟨s, hs, _⟩ := (nonidentity_overlap_iff_unique_swap w.val.val).mp w.property
    have hroot : 0 < s.first := by
      apply s.word_zero_iff.mp
      rw [hs]
      exact w.val.property
    have hfirst := s.first_lt_middle
    have hmiddle := s.middle_lt_last
    have hlast := s.last_le_size
    let f : Fin 3 → Fin n :=
      ![⟨s.first - 1, by omega⟩, ⟨s.middle - 1, by omega⟩, ⟨s.last - 1, by omega⟩]
    have hf : StrictMono f := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      · change s.first - 1 < s.middle - 1
        omega
      · change s.middle - 1 < s.last - 1
        omega
    let t : CutTriple n := OrderEmbedding.ofStrictMono f hf
    have ht : swapCuts t = s := by
      apply AdjacentIntervalSwapCuts.ext
      · change s.first - 1 + 1 = s.first
        omega
      · change s.middle - 1 + 1 = s.middle
        omega
      · change s.last - 1 + 1 = s.last
        omega
    refine ⟨t, Subtype.ext (Subtype.ext ?_)⟩
    change (swapCuts t).word = w.val.val
    rw [ht, hs]

/-- The length-three test applies to the one-line successor permutation. -/
theorem survivesThree_iff [NeZero n] (t : CutTriple n) :
    SurvivesThree t ↔ AvoidsDecreasing (successorOfWord (rootedOverlapEquiv n t).val.val) 3 :=
  ((swapCuts t).avoidsDecreasing_three_iff (rootedOverlapEquiv n t).val.property).symm

/-- A decreasing four occurs precisely when the last cut is below the size
and at least one of the swapped intervals has length greater than one. -/
theorem containsFour_iff [NeZero n] (t : CutTriple n) :
    ContainsFour t ↔ ¬ AvoidsDecreasing (successorOfWord (rootedOverlapEquiv n t).val.val) 4 := by
  let s := swapCuts t
  change (s.last < n ∧ (s.first + 1 < s.middle ∨ s.middle + 1 < s.last)) ↔
    ¬ AvoidsDecreasing (successorOfWord s.word) 4
  rw [s.avoidsDecreasing_four_iff (rootedOverlapEquiv n t).val.property]
  have hfirst := s.first_lt_middle
  have hmiddle := s.middle_lt_last
  have hlast := s.last_le_size
  omega

private def overlapSubtypeEquiv [NeZero n] (p : Equiv.Perm (Fin n) → Prop) :
    {w : RootedNonidentityOverlap n // p w.val.val} ≃
      {w : {w : Equiv.Perm (Fin n) // w 0 = 0} // w.val ≠ Equiv.refl (Fin n) ∧
        TwoIncreasingPositionBlocks w.val ∧ ShufflesIncreasingValueIntervals w.val ∧ p w.val} := by
  let q (w : {w : Equiv.Perm (Fin n) // w 0 = 0}) := p w.val
  refine (Equiv.subtypeSubtypeEquivSubtypeInter _ q).trans (Equiv.subtypeEquivRight ?_)
  intro w
  simp only [q, and_assoc]

/-- The nonidentity overlap surviving the length-three restriction. -/
theorem card_overlap_survivesThree (n : ℕ) [NeZero n] :
    Nat.card {w : {w : Equiv.Perm (Fin n) // w 0 = 0} // w.val ≠ Equiv.refl (Fin n) ∧
      TwoIncreasingPositionBlocks w.val ∧ ShufflesIncreasingValueIntervals w.val ∧
      AvoidsDecreasing (successorOfWord w.val) 3} = n - 2 :=
  (Nat.card_congr (overlapSubtypeEquiv (fun w => AvoidsDecreasing (successorOfWord w) 3)).symm).trans
    (transfer_survivesThree (rootedOverlapEquiv n)
      (fun w => AvoidsDecreasing (successorOfWord w.val.val) 3) survivesThree_iff)

/-- The overlap excluded by the length-four restriction. Both counts use
natural subtraction and include the empty overlaps at sizes one and two. -/
theorem card_overlap_containsFour (n : ℕ) [NeZero n] :
    Nat.card {w : {w : Equiv.Perm (Fin n) // w 0 = 0} // w.val ≠ Equiv.refl (Fin n) ∧
      TwoIncreasingPositionBlocks w.val ∧ ShufflesIncreasingValueIntervals w.val ∧
      ¬ AvoidsDecreasing (successorOfWord w.val) 4} = (n - 1).choose 3 - (n - 3) :=
  (Nat.card_congr (overlapSubtypeEquiv (fun w => ¬ AvoidsDecreasing (successorOfWord w) 4)).symm).trans
    (transfer_containsFour (rootedOverlapEquiv n)
      (fun w => ¬ AvoidsDecreasing (successorOfWord w.val.val) 4) containsFour_iff)

end ArcherCircular1432.OverlapCutCounts
