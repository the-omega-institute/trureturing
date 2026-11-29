/- GID: D5/S3/Quantum/AURICOmega/FixedCarrierContrastRank
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FixedCarrierContrastRank
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Give the sharp uniform real Gram rank for rational readings on C6 × ℤ. -/

import D5.S3.Geometry.FixedCarrierGramRank.Lower
import D5.S3.Geometry.FixedCarrierGramRank.Upper
import Mathlib.Tactic.NormNum

/-!
# Uniform Gram rank on a fixed carrier

This is the fixed-carrier result for Chapter 1 of *Omega Math*. The kernel and observation
points may depend on the readings. The additive carrier is always `ZMod 6 × ℤ`.
-/

namespace D5.S3.Quantum.AURICOmega.FixedCarrierContrastRank

open Omega.Geometry.FixedCarrierGramRank (IsGramKernel impossible_rank_four uniform_rank_five)

private theorem increaseRankBudget {r s : ℕ} {K : (ZMod 6 × ℤ) → (ZMod 6 × ℤ) → ℚ}
    (hK : IsGramKernel r K) (hrs : r ≤ s) : IsGramKernel s K :=
  { hK with rank := fun n v => (hK.rank n v).trans hrs }

/-- A real Gram-rank budget realizes every admissible pair of rational overlap and signed
contrast on the fixed carrier if and only if the budget is at least five. The rational
kernel is defined on the whole carrier and vanishes at the common displacement `(3, 0)`. -/
theorem covers_all_readings_iff_five_le (r : ℕ) :
    (∀ t d : ℚ, 0 ≤ t → d ^ 2 ≤ 1 - t →
      ∃ (K : (ZMod 6 × ℤ) → (ZMod 6 × ℤ) → ℚ), IsGramKernel r K ∧ K 0 (3, 0) = 0 ∧
        ∃ g h : ZMod 6 × ℤ, K 0 g = t ∧ K 0 h = (1 + d) / 2 ∧ K g h = (1 - d) / 2) ↔
      5 ≤ r := by
  constructor
  · intro covers
    by_contra! small
    obtain ⟨K, hK, _, g, h, ht, ha, hb⟩ :=
      covers (8 / 9) (1 / 3) (by norm_num) (by norm_num)
    have cap : r ≤ 4 := by omega
    exact impossible_rank_four (increaseRankBudget hK cap) g h ht (by rw [ha, hb]; norm_num)
  · intro enough t d ht hd
    obtain ⟨K, hK, hz, g, h, htg, _, ha, hb⟩ := uniform_rank_five ht hd
    exact ⟨K, increaseRankBudget hK.toIsGramKernel enough, hz, g, h, htg, ha, hb⟩

end D5.S3.Quantum.AURICOmega.FixedCarrierContrastRank
