/- GID: D5/S3/Combinatorics/Graph/YoshidaCycleProbe/CatalogCover
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-six-cycle-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Combine checked extensions to prove completeness of the order-eight catalog. -/

import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.PrefixCover
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part00
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part01
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part02
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part03
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part04
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part05
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part06
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part07
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part08
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part09
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part10
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part11
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part12
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part13
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part14
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part15
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part16
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part17
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part18
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part19
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part20
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalSteps.Part21

/-! Completeness of the eight-vertex catalog under checked relabelings. -/

namespace YoshidaCycleProbe

private def steps0To6144 (i : Nat) : Extension :=
  if i < 3072 then step8Part00 i else step8Part01 i

private theorem steps0To6144_checked : ∀ i, 0 ≤ i → i < 6144 →
    checkStep 7 catalog7 6178 catalog8 i (steps0To6144 i) = true := by
  intro i hlo hhi
  by_cases h : i < 3072
  · simpa only [steps0To6144, if_pos h] using step8Part00_checked i hlo h
  · simpa only [steps0To6144, if_neg h] using step8Part01_checked i (Nat.le_of_not_lt h) hhi

private def steps9216To15360 (i : Nat) : Extension :=
  if i < 12288 then step8Part03 i else step8Part04 i

private theorem steps9216To15360_checked : ∀ i, 9216 ≤ i → i < 15360 →
    checkStep 7 catalog7 6178 catalog8 i (steps9216To15360 i) = true := by
  intro i hlo hhi
  by_cases h : i < 12288
  · simpa only [steps9216To15360, if_pos h] using step8Part03_checked i hlo h
  · simpa only [steps9216To15360, if_neg h] using step8Part04_checked i (Nat.le_of_not_lt h) hhi

private def steps6144To15360 (i : Nat) : Extension :=
  if i < 9216 then step8Part02 i else steps9216To15360 i

private theorem steps6144To15360_checked : ∀ i, 6144 ≤ i → i < 15360 →
    checkStep 7 catalog7 6178 catalog8 i (steps6144To15360 i) = true := by
  intro i hlo hhi
  by_cases h : i < 9216
  · simpa only [steps6144To15360, if_pos h] using step8Part02_checked i hlo h
  · simpa only [steps6144To15360, if_neg h] using steps9216To15360_checked i (Nat.le_of_not_lt h) hhi

private def steps0To15360 (i : Nat) : Extension :=
  if i < 6144 then steps0To6144 i else steps6144To15360 i

private theorem steps0To15360_checked : ∀ i, 0 ≤ i → i < 15360 →
    checkStep 7 catalog7 6178 catalog8 i (steps0To15360 i) = true := by
  intro i hlo hhi
  by_cases h : i < 6144
  · simpa only [steps0To15360, if_pos h] using steps0To6144_checked i hlo h
  · simpa only [steps0To15360, if_neg h] using steps6144To15360_checked i (Nat.le_of_not_lt h) hhi

private def steps18432To24576 (i : Nat) : Extension :=
  if i < 21504 then step8Part06 i else step8Part07 i

private theorem steps18432To24576_checked : ∀ i, 18432 ≤ i → i < 24576 →
    checkStep 7 catalog7 6178 catalog8 i (steps18432To24576 i) = true := by
  intro i hlo hhi
  by_cases h : i < 21504
  · simpa only [steps18432To24576, if_pos h] using step8Part06_checked i hlo h
  · simpa only [steps18432To24576, if_neg h] using step8Part07_checked i (Nat.le_of_not_lt h) hhi

private def steps15360To24576 (i : Nat) : Extension :=
  if i < 18432 then step8Part05 i else steps18432To24576 i

private theorem steps15360To24576_checked : ∀ i, 15360 ≤ i → i < 24576 →
    checkStep 7 catalog7 6178 catalog8 i (steps15360To24576 i) = true := by
  intro i hlo hhi
  by_cases h : i < 18432
  · simpa only [steps15360To24576, if_pos h] using step8Part05_checked i hlo h
  · simpa only [steps15360To24576, if_neg h] using steps18432To24576_checked i (Nat.le_of_not_lt h) hhi

private def steps27648To33792 (i : Nat) : Extension :=
  if i < 30720 then step8Part09 i else step8Part10 i

private theorem steps27648To33792_checked : ∀ i, 27648 ≤ i → i < 33792 →
    checkStep 7 catalog7 6178 catalog8 i (steps27648To33792 i) = true := by
  intro i hlo hhi
  by_cases h : i < 30720
  · simpa only [steps27648To33792, if_pos h] using step8Part09_checked i hlo h
  · simpa only [steps27648To33792, if_neg h] using step8Part10_checked i (Nat.le_of_not_lt h) hhi

private def steps24576To33792 (i : Nat) : Extension :=
  if i < 27648 then step8Part08 i else steps27648To33792 i

private theorem steps24576To33792_checked : ∀ i, 24576 ≤ i → i < 33792 →
    checkStep 7 catalog7 6178 catalog8 i (steps24576To33792 i) = true := by
  intro i hlo hhi
  by_cases h : i < 27648
  · simpa only [steps24576To33792, if_pos h] using step8Part08_checked i hlo h
  · simpa only [steps24576To33792, if_neg h] using steps27648To33792_checked i (Nat.le_of_not_lt h) hhi

private def steps15360To33792 (i : Nat) : Extension :=
  if i < 24576 then steps15360To24576 i else steps24576To33792 i

private theorem steps15360To33792_checked : ∀ i, 15360 ≤ i → i < 33792 →
    checkStep 7 catalog7 6178 catalog8 i (steps15360To33792 i) = true := by
  intro i hlo hhi
  by_cases h : i < 24576
  · simpa only [steps15360To33792, if_pos h] using steps15360To24576_checked i hlo h
  · simpa only [steps15360To33792, if_neg h] using steps24576To33792_checked i (Nat.le_of_not_lt h) hhi

private def steps0To33792 (i : Nat) : Extension :=
  if i < 15360 then steps0To15360 i else steps15360To33792 i

private theorem steps0To33792_checked : ∀ i, 0 ≤ i → i < 33792 →
    checkStep 7 catalog7 6178 catalog8 i (steps0To33792 i) = true := by
  intro i hlo hhi
  by_cases h : i < 15360
  · simpa only [steps0To33792, if_pos h] using steps0To15360_checked i hlo h
  · simpa only [steps0To33792, if_neg h] using steps15360To33792_checked i (Nat.le_of_not_lt h) hhi

private def steps33792To39936 (i : Nat) : Extension :=
  if i < 36864 then step8Part11 i else step8Part12 i

private theorem steps33792To39936_checked : ∀ i, 33792 ≤ i → i < 39936 →
    checkStep 7 catalog7 6178 catalog8 i (steps33792To39936 i) = true := by
  intro i hlo hhi
  by_cases h : i < 36864
  · simpa only [steps33792To39936, if_pos h] using step8Part11_checked i hlo h
  · simpa only [steps33792To39936, if_neg h] using step8Part12_checked i (Nat.le_of_not_lt h) hhi

private def steps43008To49152 (i : Nat) : Extension :=
  if i < 46080 then step8Part14 i else step8Part15 i

private theorem steps43008To49152_checked : ∀ i, 43008 ≤ i → i < 49152 →
    checkStep 7 catalog7 6178 catalog8 i (steps43008To49152 i) = true := by
  intro i hlo hhi
  by_cases h : i < 46080
  · simpa only [steps43008To49152, if_pos h] using step8Part14_checked i hlo h
  · simpa only [steps43008To49152, if_neg h] using step8Part15_checked i (Nat.le_of_not_lt h) hhi

private def steps39936To49152 (i : Nat) : Extension :=
  if i < 43008 then step8Part13 i else steps43008To49152 i

private theorem steps39936To49152_checked : ∀ i, 39936 ≤ i → i < 49152 →
    checkStep 7 catalog7 6178 catalog8 i (steps39936To49152 i) = true := by
  intro i hlo hhi
  by_cases h : i < 43008
  · simpa only [steps39936To49152, if_pos h] using step8Part13_checked i hlo h
  · simpa only [steps39936To49152, if_neg h] using steps43008To49152_checked i (Nat.le_of_not_lt h) hhi

private def steps33792To49152 (i : Nat) : Extension :=
  if i < 39936 then steps33792To39936 i else steps39936To49152 i

private theorem steps33792To49152_checked : ∀ i, 33792 ≤ i → i < 49152 →
    checkStep 7 catalog7 6178 catalog8 i (steps33792To49152 i) = true := by
  intro i hlo hhi
  by_cases h : i < 39936
  · simpa only [steps33792To49152, if_pos h] using steps33792To39936_checked i hlo h
  · simpa only [steps33792To49152, if_neg h] using steps39936To49152_checked i (Nat.le_of_not_lt h) hhi

private def steps52224To58368 (i : Nat) : Extension :=
  if i < 55296 then step8Part17 i else step8Part18 i

private theorem steps52224To58368_checked : ∀ i, 52224 ≤ i → i < 58368 →
    checkStep 7 catalog7 6178 catalog8 i (steps52224To58368 i) = true := by
  intro i hlo hhi
  by_cases h : i < 55296
  · simpa only [steps52224To58368, if_pos h] using step8Part17_checked i hlo h
  · simpa only [steps52224To58368, if_neg h] using step8Part18_checked i (Nat.le_of_not_lt h) hhi

private def steps49152To58368 (i : Nat) : Extension :=
  if i < 52224 then step8Part16 i else steps52224To58368 i

private theorem steps49152To58368_checked : ∀ i, 49152 ≤ i → i < 58368 →
    checkStep 7 catalog7 6178 catalog8 i (steps49152To58368 i) = true := by
  intro i hlo hhi
  by_cases h : i < 52224
  · simpa only [steps49152To58368, if_pos h] using step8Part16_checked i hlo h
  · simpa only [steps49152To58368, if_neg h] using steps52224To58368_checked i (Nat.le_of_not_lt h) hhi

private def steps61440To66816 (i : Nat) : Extension :=
  if i < 64512 then step8Part20 i else step8Part21 i

private theorem steps61440To66816_checked : ∀ i, 61440 ≤ i → i < 66816 →
    checkStep 7 catalog7 6178 catalog8 i (steps61440To66816 i) = true := by
  intro i hlo hhi
  by_cases h : i < 64512
  · simpa only [steps61440To66816, if_pos h] using step8Part20_checked i hlo h
  · simpa only [steps61440To66816, if_neg h] using step8Part21_checked i (Nat.le_of_not_lt h) hhi

private def steps58368To66816 (i : Nat) : Extension :=
  if i < 61440 then step8Part19 i else steps61440To66816 i

private theorem steps58368To66816_checked : ∀ i, 58368 ≤ i → i < 66816 →
    checkStep 7 catalog7 6178 catalog8 i (steps58368To66816 i) = true := by
  intro i hlo hhi
  by_cases h : i < 61440
  · simpa only [steps58368To66816, if_pos h] using step8Part19_checked i hlo h
  · simpa only [steps58368To66816, if_neg h] using steps61440To66816_checked i (Nat.le_of_not_lt h) hhi

private def steps49152To66816 (i : Nat) : Extension :=
  if i < 58368 then steps49152To58368 i else steps58368To66816 i

private theorem steps49152To66816_checked : ∀ i, 49152 ≤ i → i < 66816 →
    checkStep 7 catalog7 6178 catalog8 i (steps49152To66816 i) = true := by
  intro i hlo hhi
  by_cases h : i < 58368
  · simpa only [steps49152To66816, if_pos h] using steps49152To58368_checked i hlo h
  · simpa only [steps49152To66816, if_neg h] using steps58368To66816_checked i (Nat.le_of_not_lt h) hhi

private def steps33792To66816 (i : Nat) : Extension :=
  if i < 49152 then steps33792To49152 i else steps49152To66816 i

private theorem steps33792To66816_checked : ∀ i, 33792 ≤ i → i < 66816 →
    checkStep 7 catalog7 6178 catalog8 i (steps33792To66816 i) = true := by
  intro i hlo hhi
  by_cases h : i < 49152
  · simpa only [steps33792To66816, if_pos h] using steps33792To49152_checked i hlo h
  · simpa only [steps33792To66816, if_neg h] using steps49152To66816_checked i (Nat.le_of_not_lt h) hhi

private def steps0To66816 (i : Nat) : Extension :=
  if i < 33792 then steps0To33792 i else steps33792To66816 i

private theorem steps0To66816_checked : ∀ i, 0 ≤ i → i < 66816 →
    checkStep 7 catalog7 6178 catalog8 i (steps0To66816 i) = true := by
  intro i hlo hhi
  by_cases h : i < 33792
  · simpa only [steps0To66816, if_pos h] using steps0To33792_checked i hlo h
  · simpa only [steps0To66816, if_neg h] using steps33792To66816_checked i (Nat.le_of_not_lt h) hhi

theorem cover8 : Covers 8 6178 catalog8 :=
  covers_of_replay cover7 steps0To66816 (fun i hi => steps0To66816_checked i (Nat.zero_le i) hi)

end YoshidaCycleProbe
