/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine.fbw_exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows
   digest: Certify 6,177 ordinary roots and 256 links at the exceptional root. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage0512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage1024
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage1536
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage2560
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage3072
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage3584
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage4096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage4608
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage5120
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage5632
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Coverage6144
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Patterns0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Patterns0128
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Patterns0256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Patterns0384
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Patterns0512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Patterns0640
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Patterns0768
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Patterns0896
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Patterns1024
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Patterns1152
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Exceptions
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.PatternsNine

/-! Certify 6,177 ordinary roots and 256 links at the exceptional root. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe YoshidaChainProjection
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

open D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.ChainWitness

private theorem roots0_1024 : ∀ i, 0 ≤ i → i < 1024 → checkRoot i = true :=
  replay_split coverage0000_checked coverage0512_checked

private theorem roots1024_2048 : ∀ i, 1024 ≤ i → i < 2048 → checkRoot i = true :=
  replay_split coverage1024_checked coverage1536_checked

private theorem roots2048_3072 : ∀ i, 2048 ≤ i → i < 3072 → checkRoot i = true :=
  replay_split coverage2048_checked coverage2560_checked

private theorem roots3072_4096 : ∀ i, 3072 ≤ i → i < 4096 → checkRoot i = true :=
  replay_split coverage3072_checked coverage3584_checked

private theorem roots4096_5120 : ∀ i, 4096 ≤ i → i < 5120 → checkRoot i = true :=
  replay_split coverage4096_checked coverage4608_checked

private theorem roots5120_6144 : ∀ i, 5120 ≤ i → i < 6144 → checkRoot i = true :=
  replay_split coverage5120_checked coverage5632_checked

private theorem roots0_2048 : ∀ i, 0 ≤ i → i < 2048 → checkRoot i = true :=
  replay_split roots0_1024 roots1024_2048

private theorem roots2048_4096 : ∀ i, 2048 ≤ i → i < 4096 → checkRoot i = true :=
  replay_split roots2048_3072 roots3072_4096

private theorem roots4096_6144 : ∀ i, 4096 ≤ i → i < 6144 → checkRoot i = true :=
  replay_split roots4096_5120 roots5120_6144

private theorem roots0_4096 : ∀ i, 0 ≤ i → i < 4096 → checkRoot i = true :=
  replay_split roots0_2048 roots2048_4096

private theorem roots4096_6178 : ∀ i, 4096 ≤ i → i < 6178 → checkRoot i = true :=
  replay_split roots4096_6144 coverage6144_checked

private theorem roots0_6178 : ∀ i, 0 ≤ i → i < 6178 → checkRoot i = true :=
  replay_split roots0_4096 roots4096_6178

private theorem patterns0_256 : ∀ i, 0 ≤ i → i < 256 → checkPattern8 i = true :=
  replay_split patterns0000_checked patterns0128_checked

private theorem patterns256_512 : ∀ i, 256 ≤ i → i < 512 → checkPattern8 i = true :=
  replay_split patterns0256_checked patterns0384_checked

private theorem patterns512_768 : ∀ i, 512 ≤ i → i < 768 → checkPattern8 i = true :=
  replay_split patterns0512_checked patterns0640_checked

private theorem patterns768_1024 : ∀ i, 768 ≤ i → i < 1024 → checkPattern8 i = true :=
  replay_split patterns0768_checked patterns0896_checked

private theorem patterns1024_1216 : ∀ i, 1024 ≤ i → i < 1216 → checkPattern8 i = true :=
  replay_split patterns1024_checked patterns1152_checked

private theorem patterns0_512 : ∀ i, 0 ≤ i → i < 512 → checkPattern8 i = true :=
  replay_split patterns0_256 patterns256_512

private theorem patterns512_1024 : ∀ i, 512 ≤ i → i < 1024 → checkPattern8 i = true :=
  replay_split patterns512_768 patterns768_1024

private theorem patterns0_1024 : ∀ i, 0 ≤ i → i < 1024 → checkPattern8 i = true :=
  replay_split patterns0_512 patterns512_1024

private theorem patterns0_1216 : ∀ i, 0 ≤ i → i < 1216 → checkPattern8 i = true :=
  replay_split patterns0_1024 patterns1024_1216

theorem allRoots (i : Nat) (hi : i < 6178) : checkRoot i = true :=
  roots0_6178 i (Nat.zero_le i) hi

theorem rootBounds (i : Nat) (hi : i < 6178) : catalog8 i < 2 ^ 28 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (allRoots i hi)).1

theorem ordinaryRows (i : Nat) (hi : i < 6178) (hne : i ≠ exceptionalIndex) :
    ∃ r : ChainRow 7 8, checkWitness targetEdges (catalog8 i) r = true := by
  have skip : (i == exceptionalIndex) = false := by
    cases h : i == exceptionalIndex
    · rfl
    · exact (hne (beq_iff_eq.mp h)).elim
  have h := (Bool.and_eq_true_iff.mp (allRoots i hi)).2
  change ((i == exceptionalIndex) || ((assigned i < 1216 : Bool) &&
    (pattern8 (assigned i)).fits (catalog8 i))) = true at h
  rw [skip, Bool.false_or] at h
  obtain ⟨bound, fit⟩ := Bool.and_eq_true_iff.mp h
  have checked := patterns0_1216 (assigned i) (Nat.zero_le _) (of_decide_eq_true bound)
  exact ⟨_, Pattern.sound checked fit⟩

theorem exceptionalRows (link : Nat) (hl : link < 256) :
    ∃ r : ChainRow 7 9,
      checkWitness targetEdges (extendMask (catalog8 exceptionalIndex) link) r = true := by
  obtain ⟨bound, fit⟩ := Bool.and_eq_true_iff.mp (exceptions_checked link (Nat.zero_le _) hl)
  have checked := patternsnine_checked (choose9 link) (Nat.zero_le _) (of_decide_eq_true bound)
  exact ⟨_, Pattern.sound checked fit⟩

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 182

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
