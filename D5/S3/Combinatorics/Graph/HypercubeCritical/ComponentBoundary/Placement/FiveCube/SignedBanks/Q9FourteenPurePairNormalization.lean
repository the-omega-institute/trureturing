/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPurePairNormalization
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Translations and permutations normalize an ordered pair of exceptional transverse banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureComplete

/-! Translations and permutations normalize an ordered pair of exceptional transverse banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPurePairNormalization

open Finset
open Q9MonochromaticProfiles (Mask maskFlip)
open private translateMask translateMask_zero translateMask_flip permutationAt from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits
open private relabel relabel_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-- The four possible second words after translating the first to zero and
permuting the differing coordinates into the first positions. -/
def second (distance : Fin 4) : Mask :=
  Fin.ofNat 16 (2 ^ (distance.val + 1) - 1)

private theorem relabel_nonzero :
    ∀ p : Mask, p ≠ 0 → ∃ d : Fin 4, ∃ k : Fin 24,
      relabel (permutationAt k) p = second d := by decide +kernel

private theorem relabel_zero :
    ∀ k : Fin 24, relabel (permutationAt k) (0 : Mask) = 0 := by decide +kernel

/-- Every ordered pair of distinct exceptional masks can be normalized by
a transverse cube action, preserving the choice of which mask is first. -/
theorem normalize_pair {p q : Mask} (hne : p ≠ q) :
    ∃ (d : Fin 4) (E : Mask ≃ Mask) (π : Equiv.Perm (Fin 4)),
      E p = 0 ∧ E q = second d ∧
      ∀ r i, E (maskFlip r i) = maskFlip (E r) (π i) := by
  have hp : translateMask p q ≠ 0 := by
    intro h
    exact hne ((translateMask p).injective ((translateMask_zero p).trans h.symm))
  obtain ⟨d, k, hk⟩ := relabel_nonzero _ hp
  refine ⟨d, (translateMask p).trans (relabel (permutationAt k)), permutationAt k, ?_, hk, ?_⟩
  · rw [Equiv.trans_apply, translateMask_zero, relabel_zero]
  · intro r i
    simp only [Equiv.trans_apply, translateMask_flip, relabel_flip]

/-- For a chosen support pair with two exceptional banks, the smaller pure
colour occupies at most seven of the fourteen pure masks. -/
theorem small_pure_support {R B E : Finset Mask}
    (hE : E.card = 2)
    (hcompl : ∀ p ∉ E, p ∈ R ↔ p ∉ B)
    (hle : (R \ E).card ≤ (B \ E).card) : (R \ E).card ≤ 7 := by
  have hd : Disjoint (R \ E) (B \ E) := by
    rw [disjoint_left]
    intro p hp hq
    exact (hcompl p (mem_sdiff.mp hp).2).mp (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1
  have hu : (R \ E) ∪ (B \ E) = univ \ E := by
    ext p
    by_cases hp : p ∈ E
    · simp [hp]
    · simp [hp, hcompl p hp, or_comm]
      exact Classical.em _
  have hc := card_union_of_disjoint hd
  rw [hu, card_sdiff_of_subset (subset_univ E), card_univ, Fintype.card_fin, hE] at hc
  omega

#print axioms normalize_pair
#print axioms small_pure_support

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPurePairNormalization
