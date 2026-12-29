/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly
   mirror-E: none(waiver:count-assembly)
   anchors: [mathlib/module/Mathlib.Data.Set.Card]
   utility: none
   digest: The circular 1432 count follows from the four rooted side counts. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherAvoiderClassification
import D5.S3.Combinatorics.RotationAvoidance.ArcherCountingArithmetic
import D5.S3.Combinatorics.RotationAvoidance.ArcherCyclicTotalCount
import D5.S3.Combinatorics.RotationAvoidance.ArcherExactCountRanges
import D5.S3.Combinatorics.RotationAvoidance.ArcherOverlapCounts
import D5.S3.Combinatorics.RotationAvoidance.ArcherRootedCycleBridge
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Tauto

/-! Assemble the exact circular 1432 count from the rooted side cardinalities. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArcherCircular1432.CountAssembly

/-- A permutation word rooted at its minimum label. -/
abbrev RootedWord (n : ℕ) [NeZero n] := {w : Equiv.Perm (Fin n) // w 0 = 0}

variable {n : ℕ}

private def rootedAvoiders (n : ℕ) [NeZero n] : Set (RootedWord n) :=
  {w | TwoIncreasingPositionBlocks w.val ∨ ShufflesIncreasingValueIntervals w.val}

private def rootedSide [NeZero n] (side : (Fin n → Fin n) → Prop)
    (p : Equiv.Perm (Fin n) → Prop) : Set (RootedWord n) :=
  {w | w.val ≠ Equiv.refl (Fin n) ∧ side w.val ∧ p (successorOfWord w.val)}

private theorem mem_side_union [NeZero n] (p : Equiv.Perm (Fin n) → Prop)
    (w : RootedWord n) :
    w ∈ rootedSide TwoIncreasingPositionBlocks p ∪ rootedSide ShufflesIncreasingValueIntervals p ↔
    w ∈ rootedAvoiders n ∧ w.val ≠ Equiv.refl (Fin n) ∧ p (successorOfWord w.val) := by
  simp only [rootedSide, rootedAvoiders, Set.mem_union, Set.mem_ofPred_eq]
  tauto

private theorem ncard_side_union_add_overlap [NeZero n] (p : Equiv.Perm (Fin n) → Prop)
    {sideCount overlapCount : ℕ}
    (hpos : Nat.card {w : RootedWord n // w.val ≠ Equiv.refl (Fin n) ∧
      TwoIncreasingPositionBlocks w.val ∧ p (successorOfWord w.val)} = sideCount)
    (hvalue : Nat.card {w : RootedWord n // w.val ≠ Equiv.refl (Fin n) ∧
      ShufflesIncreasingValueIntervals w.val ∧ p (successorOfWord w.val)} = sideCount)
    (hoverlap : Nat.card {w : RootedWord n // w.val ≠ Equiv.refl (Fin n) ∧
      TwoIncreasingPositionBlocks w.val ∧ ShufflesIncreasingValueIntervals w.val ∧
      p (successorOfWord w.val)} = overlapCount) :
    (rootedSide TwoIncreasingPositionBlocks p ∪
      rootedSide ShufflesIncreasingValueIntervals p).ncard + overlapCount = 2 * sideCount := by
  let a := rootedSide TwoIncreasingPositionBlocks p
  let b := rootedSide ShufflesIncreasingValueIntervals p
  let both : Set (RootedWord n) := {w | w.val ≠ Equiv.refl (Fin n) ∧
    TwoIncreasingPositionBlocks w.val ∧ ShufflesIncreasingValueIntervals w.val ∧
    p (successorOfWord w.val)}
  have hboth : a ∩ b = both := by
    apply Set.ext
    intro w
    simp only [a, b, both, rootedSide, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have ha : a.ncard = sideCount := by
    rw [← Nat.card_coe_set_eq a]
    exact hpos
  have hb : b.ncard = sideCount := by
    rw [← Nat.card_coe_set_eq b]
    exact hvalue
  have hi : both.ncard = overlapCount := by
    rw [← Nat.card_coe_set_eq both]
    exact hoverlap
  have h := Set.ncard_union_add_ncard_inter a b
  rw [hboth, ha, hb, hi] at h
  simpa only [two_mul] using h

/-- Transport one-line conditions through the existing minimum-rooted cycle equivalence. -/
private noncomputable def rootedAvoiderEquiv (n : ℕ) [NeZero n]
    (p : Equiv.Perm (Fin n) → Prop) :
    {π : Equiv.Perm (Fin n) // IsSingleCycle π ∧ p π ∧ Avoids1432InEveryRotation π} ≃
      {w : RootedWord n // p (successorOfWord w.val) ∧ w ∈ rootedAvoiders n} := by
  refine (Equiv.subtypeSubtypeEquivSubtypeInter (IsSingleCycle (n := n))
    (fun π => p π ∧ Avoids1432InEveryRotation π)).symm.trans ?_
  refine (singleCycleEquivRootedWord n).subtypeEquiv ?_
  intro π
  change (p π.val ∧ Avoids1432InEveryRotation π.val) ↔
    (p (successorOfWord (cycleWordEquiv π.val π.property 0)) ∧
      (TwoIncreasingPositionBlocks (cycleWord π.val 0) ∨
        ShufflesIncreasingValueIntervals (cycleWord π.val 0)))
  rw [successorOfWord_cycleWordEquiv π.property 0]
  exact and_congr Iff.rfl (avoids1432_iff_minimum_rooted_positionBlocks_or_valueShuffle π.property)

private theorem ncard_rootedAvoiders (n : ℕ) [NeZero n] (hn : 0 < n) :
    (rootedAvoiders n).ncard = 2 ^ n + 1 - (2 * n + n.choose 3) := by
  rw [← Nat.card_coe_set_eq (rootedAvoiders n)]
  let e := rootedAvoiderEquiv n (fun _ => True)
  calc
    _ = Nat.card {w : RootedWord n // True ∧ w ∈ rootedAvoiders n} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w =>
        Iff.intro (fun h : w ∈ rootedAvoiders n => ⟨True.intro, h⟩) And.right)
    _ = Nat.card {π : Equiv.Perm (Fin n) // IsSingleCycle π ∧ True ∧ Avoids1432InEveryRotation π} :=
      Nat.card_congr e.symm
    _ = Nat.card {π : Equiv.Perm (Fin n) // IsSingleCycle π ∧ Avoids1432InEveryRotation π} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
        and_congr Iff.rfl ⟨And.right, fun h => ⟨True.intro, h⟩⟩)
    _ = _ := card_singleCycle_avoids1432 n hn

private theorem count_small (n k : ℕ) (hn : 0 < n) (hsmall : n ≤ 2) (hk : n < k) :
    count n k = 1 := by
  let e : {π : Equiv.Perm (Fin n) //
      IsSingleCycle π ∧ AvoidsDecreasing π k ∧ Avoids1432InEveryRotation π} ≃
      {π : Equiv.Perm (Fin n) // IsSingleCycle π ∧ Avoids1432InEveryRotation π} :=
    Equiv.subtypeEquivRight fun π => by
      have hav : AvoidsDecreasing π k := by
        rintro ⟨i, hi, _⟩
        exact (not_le_of_gt hk) (Fin.le_of_injective i hi.injective)
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hav, h.2⟩⟩
  rw [count, Nat.card_congr e, card_singleCycle_avoids1432 n hn]
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl <;> decide

private theorem identity_avoidsDecreasing (n k : ℕ) (hk : 3 ≤ k) :
    AvoidsDecreasing (successorOfWord (Equiv.refl (Fin n))) k := by
  cases n with
  | zero =>
    rintro ⟨i, hi, _⟩
    have := Fin.le_of_injective i hi.injective
    omega
  | succ m =>
    rw [avoidsDecreasing_successorOfWord_iff]
    rintro ⟨i, hi, hd⟩
    change StrictMono i at hi
    change StrictAnti (fun j => finRotate (m + 1) (i j)) at hd
    let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    let c : Fin k := ⟨2, by omega⟩
    have hab : a < b := Fin.lt_def.mpr (by decide : (0 : ℕ) < 1)
    have hbc : b < c := Fin.lt_def.mpr (by decide : (1 : ℕ) < 2)
    have haLast := ((hi hab).trans_le (i b).le_last).ne
    have hbLast := ((hi hbc).trans_le (i c).le_last).ne
    have hinc : finRotate (m + 1) (i a) < finRotate (m + 1) (i b) := by
      rw [Fin.lt_def, coe_finRotate_of_ne_last haLast, coe_finRotate_of_ne_last hbLast]
      exact Nat.add_lt_add_right (Fin.lt_def.mp (hi hab)) 1
    exact hinc.not_gt (hd hab)

/-- The two side counts determine the circular count at the length-three cutoff. -/
theorem count_eq_formula_three_of_side_counts (n : ℕ) [NeZero n]
    (hpos : Nat.card {w : RootedWord n // w.val ≠ Equiv.refl (Fin n) ∧
      TwoIncreasingPositionBlocks w.val ∧ AvoidsDecreasing (successorOfWord w.val) 3} =
      (n - 1) ^ 2 / 4)
    (hvalue : Nat.card {w : RootedWord n // w.val ≠ Equiv.refl (Fin n) ∧
      ShufflesIncreasingValueIntervals w.val ∧ AvoidsDecreasing (successorOfWord w.val) 3} =
      (n - 1) ^ 2 / 4) :
    count n 3 = formula n 3 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hsmall : n ≤ 2
  · have h := count_small n 3 hn hsmall (by omega)
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl <;> exact h
  let p (π : Equiv.Perm (Fin n)) := AvoidsDecreasing π 3
  let good : Set (RootedWord n) := {w | p (successorOfWord w.val) ∧ w ∈ rootedAvoiders n}
  let u := rootedSide TwoIncreasingPositionBlocks p ∪ rootedSide ShufflesIncreasingValueIntervals p
  let identity : RootedWord n := ⟨Equiv.refl (Fin n), rfl⟩
  have hid : identity ∈ good := by
    have hblocks : TwoIncreasingPositionBlocks identity.val := by
      refine ⟨n, le_rfl, ?_, ?_⟩
      all_goals
        intro a ha b hb hab
        exact hab
    exact ⟨identity_avoidsDecreasing n 3 (by decide), Or.inl hblocks⟩
  have hnot : identity ∉ u :=
    fun h => ((mem_side_union p identity).mp h).2.1 rfl
  have hsplit : good = insert identity u := by
    apply Set.ext
    intro w
    simp only [good, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · intro hw
      by_cases he : w.val = Equiv.refl (Fin n)
      · exact Or.inl (Subtype.ext he)
      · exact Or.inr ((mem_side_union p w).mpr ⟨hw.2, he, hw.1⟩)
    · rintro (rfl | hw)
      · exact hid
      · obtain ⟨ha, _, hp⟩ := (mem_side_union p w).mp hw
        exact ⟨hp, ha⟩
  have hu : u.ncard + (n - 2) = 2 * ((n - 1) ^ 2 / 4) :=
    ncard_side_union_add_overlap p hpos hvalue (OverlapCutCounts.card_overlap_survivesThree n)
  calc
    count n 3 = good.ncard := by
      rw [← Nat.card_coe_set_eq good]
      exact Nat.card_congr (rootedAvoiderEquiv n p)
    _ = 1 + 2 * ((n - 1) ^ 2 / 4) - (n - 2) := by
      rw [hsplit, Set.ncard_insert_of_notMem hnot]
      omega
    _ = formula n 3 := ArcherCountingArithmetic.length_at_most_two n (by omega)

/-- Subtract the union of the two disallowed classes from the unrestricted count. -/
theorem count_eq_formula_four_of_side_counts (n : ℕ) [NeZero n]
    (hpos : 3 ≤ n → Nat.card {w : RootedWord n // w.val ≠ Equiv.refl (Fin n) ∧
      TwoIncreasingPositionBlocks w.val ∧ ¬ AvoidsDecreasing (successorOfWord w.val) 4} =
      2 ^ (n - 2) - n ^ 2 / 4)
    (hvalue : 3 ≤ n → Nat.card {w : RootedWord n // w.val ≠ Equiv.refl (Fin n) ∧
      ShufflesIncreasingValueIntervals w.val ∧ ¬ AvoidsDecreasing (successorOfWord w.val) 4} =
      2 ^ (n - 2) - n ^ 2 / 4) :
    count n 4 = formula n 4 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hsmall : n ≤ 2
  · simpa only [formula, if_pos hsmall] using count_small n 4 hn hsmall (by omega)
  have hn3 : 3 ≤ n := by omega
  let p (π : Equiv.Perm (Fin n)) := ¬ AvoidsDecreasing π 4
  let good : Set (RootedWord n) :=
    {w | AvoidsDecreasing (successorOfWord w.val) 4 ∧ w ∈ rootedAvoiders n}
  let u := rootedSide TwoIncreasingPositionBlocks p ∪ rootedSide ShufflesIncreasingValueIntervals p
  have hsub : u ⊆ rootedAvoiders n := fun w hw => ((mem_side_union p w).mp hw).1
  have hsplit : good = rootedAvoiders n \ u := by
    apply Set.ext
    intro w
    simp only [good, Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨hav, hc⟩
      exact ⟨hc, fun hu => ((mem_side_union p w).mp hu).2.2 hav⟩
    · rintro ⟨hc, hnot⟩
      refine ⟨?_, hc⟩
      by_cases hav : AvoidsDecreasing (successorOfWord w.val) 4
      · exact hav
      · have hne : w.val ≠ Equiv.refl (Fin n) := by
          intro he
          apply hav
          rw [he]
          exact identity_avoidsDecreasing n 4 (by decide)
        exact (hnot ((mem_side_union p w).mpr ⟨hc, hne, hav⟩)).elim
  have hsum : u.ncard + ((n - 1).choose 3 - (n - 3)) = 2 * (2 ^ (n - 2) - n ^ 2 / 4) :=
    ncard_side_union_add_overlap p (hpos hn3) (hvalue hn3)
      (OverlapCutCounts.card_overlap_containsFour n)
  have hu : u.ncard = 2 * (2 ^ (n - 2) - n ^ 2 / 4) - ((n - 1).choose 3 - (n - 3)) := by
    omega
  have hform : formula n 4 = 2 ^ (n - 1) - (3 * (n - 2) + 1) / 2 := by
    simp only [formula, if_neg hsmall]
  calc
    count n 4 = good.ncard := by
      rw [← Nat.card_coe_set_eq good]
      exact Nat.card_congr (rootedAvoiderEquiv n (fun π => AvoidsDecreasing π 4))
    _ = (rootedAvoiders n).ncard - u.ncard := by rw [hsplit, Set.ncard_sdiff' hsub]
    _ = formula n 4 := by
      rw [ncard_rootedAvoiders n hn, hu, hform]
      exact ArcherCountingArithmetic.k_four n hn3

/-- The original positive-`n`, positive-`k` target follows from the four side counts. -/
theorem wishpool_target_of_side_counts
    (hposThree : ∀ (n : ℕ) [NeZero n], Nat.card {w : RootedWord n //
      w.val ≠ Equiv.refl (Fin n) ∧ TwoIncreasingPositionBlocks w.val ∧
      AvoidsDecreasing (successorOfWord w.val) 3} = (n - 1) ^ 2 / 4)
    (hvalueThree : ∀ (n : ℕ) [NeZero n], Nat.card {w : RootedWord n //
      w.val ≠ Equiv.refl (Fin n) ∧ ShufflesIncreasingValueIntervals w.val ∧
      AvoidsDecreasing (successorOfWord w.val) 3} = (n - 1) ^ 2 / 4)
    (hposFour : ∀ (n : ℕ) [NeZero n], 3 ≤ n → Nat.card {w : RootedWord n //
      w.val ≠ Equiv.refl (Fin n) ∧ TwoIncreasingPositionBlocks w.val ∧
      ¬ AvoidsDecreasing (successorOfWord w.val) 4} = 2 ^ (n - 2) - n ^ 2 / 4)
    (hvalueFour : ∀ (n : ℕ) [NeZero n], 3 ≤ n → Nat.card {w : RootedWord n //
      w.val ≠ Equiv.refl (Fin n) ∧ ShufflesIncreasingValueIntervals w.val ∧
      ¬ AvoidsDecreasing (successorOfWord w.val) 4} = 2 ^ (n - 2) - n ^ 2 / 4) :
    ArcherCircular1432.enumerationStatement := by
  intro n k hn hk
  have hpos : 0 < n := by omega
  letI : NeZero n := ⟨Nat.ne_of_gt hpos⟩
  by_cases hlarge : 5 ≤ k
  · exact count_eq_formula_ge_five n k hpos hlarge
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl
  · exact count_eq_formula_one n hpos
  · exact count_eq_formula_two n hpos
  · exact count_eq_formula_three_of_side_counts n (hposThree n) (hvalueThree n)
  · exact count_eq_formula_four_of_side_counts n (hposFour n) (hvalueFour n)

end ArcherCircular1432.CountAssembly
