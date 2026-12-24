/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleWitness
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two odd-use six-sets on support A share exactly three rows. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CompletionExample

/-! The sharpness witnesses from Research 23, comment 7866923650. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

private theorem belongs (i : Fin 56) : exampleRow i ∈ exampleDesign :=
  mem_image_of_mem _ (mem_univ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks the two incidence profiles and their common rows.
theorem triple_witness :
    ∃ A B : Finset (Finset ℕ), A.card = 6 ∧ B.card = 6 ∧
      A ⊆ exampleDesign ∧ B ⊆ exampleDesign ∧ OddUses A ∧ OddUses B ∧ (A ∩ B).card = 3 := by
  refine ⟨{exampleRow 0, exampleRow 1, exampleRow 3, exampleRow 2, exampleRow 30,
      exampleRow 31},
    {exampleRow 0, exampleRow 1, exampleRow 3, exampleRow 25, exampleRow 41,
      exampleRow 43}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · simp [insert_subset_iff, belongs]
  · simp [insert_subset_iff, belongs]
  · unfold OddUses
    decide +kernel
  · unfold OddUses
    decide +kernel
  · decide +kernel

end CPECCBridge.Biplane
