/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOfGeometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fully occupied eight-pure configuration yields an exact incidence profile on a representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedProfileCaps
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightMonochromaticPure
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits

/-! Transport the counts of the cubic components to a transverse orbit representative. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOfGeometry

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCubeComponentBoundary (regular_directions)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9SevenPureNumericalProfile (Counts Admissible mixed)
open Q9GeometricNumericalBridge
open Q9DisconnectedProfileCaps (Caps)
open Q9DisconnectedEightPureOrbits (covered representative representatives)
open Q9EightPureOppositeEdges (no_monochromatic_eight_pure no_opposite_pure_edges)
open private component mem_pureMasks pure_union_iff from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9GeometricNumericalData
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter

open Classical in
/-- A fully occupied eight-pure candidate yields one of the disconnected
incidence profiles with both possible changes of coordinates accounted for. -/
theorem normalized_profile {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ i, i ∉ univ.map e ↔ ∃ a, g a = i)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (height : (pureWords C D b g).card = 8)
    (hfull : ∀ p : Q 4, (bank (C ∪ D) g b p).Nonempty)
    (hsize : C.card + D.card = 258) :
    ∃ (i : Fin 66) (K : Counts),
      let P : Bool → Finset Mask := fun c => if c then (representative i).2 else (representative i).1
      Admissible K P false ∧ Caps K P := by
  let P := pureMasks C D b g
  let W := pureWords C D b g
  let colour (p : Q 4) : Bool := decide (bank C g b p = ∅)
  have hW (p : Q 4) :
      p ∈ W ↔ ((bank C g b p).Nonempty ∧ bank D g b p = ∅) ∨
        (bank C g b p = ∅ ∧ (bank D g b p).Nonempty) := by
    simp [W, pureWords]
  have hcolour (p : Q 4) (hp : p ∈ W) :
      if colour p then bank C g b p = ∅ else bank D g b p = ∅ := by
    rcases (hW p).mp hp with ⟨hC, hD⟩ | ⟨hC, hD⟩
    · simpa [colour, hC.ne_empty] using hD
    · simp [colour, hC]
  have hm (p : Q 4) (hp : p ∉ W) :
      (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty := by
    obtain ⟨x, hx⟩ := hfull p
    obtain ⟨hxU, hxp, hxg⟩ := mem_bank.mp hx
    rcases mem_union.mp hxU with hxC | hxD
    · have hC : (bank C g b p).Nonempty := ⟨x, mem_bank.mpr ⟨hxC, hxp, hxg⟩⟩
      exact ⟨hC, nonempty_iff_ne_empty.mpr (fun hz => hp ((hW p).mpr (Or.inl ⟨hC, hz⟩)))⟩
    · have hD : (bank D g b p).Nonempty := ⟨x, mem_bank.mpr ⟨hxD, hxp, hxg⟩⟩
      exact ⟨nonempty_iff_ne_empty.mpr (fun hz => hp ((hW p).mpr (Or.inr ⟨hz, hD⟩))), hD⟩
  have hm' (p : Mask) (hp : p ∈ mixed P) :
      (bank C g b (cubeMask p)).Nonempty ∧ (bank D g b (cubeMask p)).Nonempty := by
    apply hm
    intro hw
    exact (mem_sdiff.mp hp).2 ((pure_union_iff p).mpr hw)
  have hdis : Disjoint (P false) (P true) := by
    apply disjoint_left.mpr
    intro p hL hR
    exact (mem_pureMasks.mp hL).1.ne_empty (mem_pureMasks.mp hR).2
  have hmap : (P false ∪ P true).map cubeMask.toEmbedding = W := by
    ext p
    obtain ⟨q, rfl⟩ := cubeMask.surjective p
    rw [mem_map_equiv, cubeMask.symm_apply_apply]
    exact pure_union_iff q
  have hcount : (P false).card + (P true).card = 8 := by
    rw [← card_union_of_disjoint hdis, ← card_map cubeMask.toEmbedding, hmap]
    exact height
  have hb (c : Bool) : (P c).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hn
    by_cases cb : c = false
    · subst c
      apply no_monochromatic_eight_pure b g e hcover hsep hinside hc hd hrC hrD W height ?_ hm hsize
      intro p hp
      rcases (hW p).mp hp with h | h
      · have hmem : cubeMask.symm p ∈ P false := mem_pureMasks.mpr (by simpa [component] using h)
        simpa [hn] using hmem
      · exact h.1
    · have hct : c = true := by cases c <;> simp_all
      subst c
      have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) :
          2 ≤ hammingDist x y := hammingDist_comm y x ▸ hsep y hy x hx
      have hin' : ∀ T ∈ minimumDisplacements D C b 2, ¬ T ⊆ univ.map e := by
        rw [minimumDisplacements_swap_two D C b]
        exact hinside
      apply no_monochromatic_eight_pure b g e hcover hsep' hin' hd hc hrD hrC W height ?_
        (fun p hp => (hm p hp).symm) (by omega)
      intro p hp
      rcases (hW p).mp hp with h | h
      · exact h.2
      · have hmem : cubeMask.symm p ∈ P true := mem_pureMasks.mpr (by simpa [component] using h.symm)
        simpa [hn] using hmem
  have hcolourMem {c : Bool} {p : Mask} (hp : p ∈ P c) : colour (cubeMask p) = c := by
    obtain ⟨hh, hz⟩ := mem_pureMasks.mp hp
    cases c
    · have hh' : (bank C g b (cubeMask p)).Nonempty := hh
      simp [colour, hh'.ne_empty]
    · have hz' : bank C g b (cubeMask p) = ∅ := hz
      simp [colour, hz']
  have hmW {c : Bool} {p : Mask} (hp : p ∈ P c) : cubeMask p ∈ W :=
    (pure_union_iff p).mp (by cases c; exact mem_union_left _ hp; exact mem_union_right _ hp)
  have hedge (c : Bool) (p : Mask) (hp : p ∈ P c) (i : Fin 4) : maskFlip p i ∉ P (!c) := by
    intro hq
    have hadj : (hypercube 4).Adj (cubeMask p) (cubeMask (maskFlip p i)) := by
      rw [decode_flip]
      exact BalancedCriticalSpectrum.flip_adj (cubeMask p) i
    have h := no_opposite_pure_edges b g e hcover hsep hinside hc hd hrC hrD
      hj hk hjk hmissing W height colour hcolour hm hsize (fun p _ => hfull p)
      (hmW hp) (hmW hq) hadj
    rw [hcolourMem hp, hcolourMem hq] at h
    cases c <;> simp at h
  have ⟨hA, hB⟩ := of_disconnected_eight_pure b e g hcover hsep hinside hj hk hjk
    hmissing hc hd hrC hrD hsize height hb hm' hedge
  have hCaps := Q9DisconnectedProfileCaps.of_geometry b e g hcover hsep hinside hc hd
    (fun x hx => regular_directions C hrC hx) (fun x hx => regular_directions D hrD hx)
    hj hk hjk hmissing hm' hA hB
  obtain ⟨c, E, σ, hE, hR⟩ := covered hdis hcount (hb false) (hb true) (hedge false)
  obtain ⟨i, _, hi⟩ := mem_image.mp hR
  let P' : Bool → Finset Mask := fun d => if d then P (!c) else P c
  have hP' : (fun d => (P' d).map E.toEmbedding) =
      (fun d => if d then (representative i).2 else (representative i).1) := by
    funext d
    cases d
    · exact (congrArg Prod.fst hi).symm
    · exact (congrArg Prod.snd hi).symm
  suffices ∃ K : Counts, Admissible K P' false ∧ Caps K P' by
    obtain ⟨K, hK, hCaps⟩ := this
    exact ⟨i, K.reindex E σ, hP' ▸ hK.reindex E σ hE, hP' ▸ hCaps.reindex E σ hE⟩
  cases c
  · have hp : P' = P := by funext d; cases d <;> rfl
    rw [hp]
    exact ⟨_, hA, hCaps⟩
  · have hp : P' = (fun d => P (!d)) := by funext d; cases d <;> rfl
    rw [hp]
    exact ⟨_, hA.swapColours, hCaps.swapColours⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOfGeometry
