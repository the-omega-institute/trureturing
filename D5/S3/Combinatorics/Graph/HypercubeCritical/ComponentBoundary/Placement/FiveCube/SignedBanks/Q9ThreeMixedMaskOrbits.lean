import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits

/-! A six-element cover for the three exceptional transverse masks in the
(Q_9) five-free-axis branch. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeMixedMaskOrbits

open Finset
open Q9MonochromaticProfiles (Mask maskFlip)
open private translateMask translateMask_zero translateMask_flip actionAt axesAt actionAt_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits

/-- Representative triples for the coordinate action on the transverse cube. -/
def representative : Fin 6 → Finset Mask
  | 0 => {0, 1, 2}
  | 1 => {0, 1, 6}
  | 2 => {0, 1, 14}
  | 3 => {0, 3, 5}
  | 4 => {0, 3, 12}
  | 5 => {0, 3, 13}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem translated_cover :
    ∀ p q : Mask, p = 0 ∨ q = 0 ∨ p = q ∨ ∃ a : Fin 384, ∃ k : Fin 6,
      ({0, p, q} : Finset Mask).map (actionAt a).toEmbedding = representative k := by
  decide +kernel

/-- Translations and coordinate permutations send any three distinct transverse
banks to one of the six representative triples. The permutation on directions
is returned with the relabeling so that the incidence profiles can be transported. -/
theorem exists_representative {T : Finset Mask} (hT : T.card = 3) :
    ∃ (k : Fin 6) (E : Mask ≃ Mask) (π : Equiv.Perm (Fin 4)),
      T.map E.toEmbedding = representative k ∧
      ∀ p i, E (maskFlip p i) = maskFlip (E p) (π i) := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := card_eq_three.mp hT
  let shift := translateMask u
  have hz : shift u = 0 := translateMask_zero u
  have hnv : shift v ≠ 0 := fun h => huv (shift.injective (hz.trans h.symm))
  have hnw : shift w ≠ 0 := fun h => huw (shift.injective (hz.trans h.symm))
  have hne : shift v ≠ shift w := shift.injective.ne hvw
  obtain ⟨a, k, hk⟩ := (translated_cover (shift v) (shift w)).resolve_left hnv
    |>.resolve_left hnw |>.resolve_left hne
  refine ⟨k, shift.trans (actionAt a), axesAt a, ?_, ?_⟩
  · simpa only [map_insert, map_singleton, Equiv.toEmbedding_apply, Equiv.trans_apply, hz] using hk
  · intro p i
    simp only [Equiv.trans_apply, shift, translateMask_flip, actionAt_flip]

#print axioms exists_representative

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeMixedMaskOrbits
