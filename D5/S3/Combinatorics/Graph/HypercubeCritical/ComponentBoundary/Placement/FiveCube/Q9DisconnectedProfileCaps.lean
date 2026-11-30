/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedProfileCaps
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The additional geometric constraints are invariant under transverse symmetries and colour exchange. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SevenPureProfileTransport

/-! The additional incidence inequalities respect transverse changes of
coordinates and interchange of the two components. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DisconnectedProfileCaps

open Finset
open Q9MonochromaticProfiles (Mask maskFlip cubeMask)
open Q9SevenPureNumericalProfile
open Q9GeometricNumericalBridge (ProbeBounds counts pureMasks)
open Q9DisconnectedEightPureRows
open BalancedCriticalSpectrum (Q IsBalanced)
open Q9TransverseEdgeProfile (bank)
open Q9MinimumDistanceOperator (minimumDisplacements)
open BalancedCubeComponentBoundary (directions)
open private component from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9GeometricNumericalData

structure Caps (K : Counts) (P : Bool → Finset Mask) extends ProbeBounds K : Prop where
  crossChosen : ∀ c p i, K.chosen c p + K.chosen (!c) (maskFlip p i) ≤ 16
  crossOpposite : ∀ c p i, K.chosen c p + K.opposite (!c) (maskFlip p i) ≤ 16
  mixedOpposite : ∀ c p, p ∈ mixed P →
    let n := K.chosen c p
    let m := K.opposite (!c) p
    m ≤ 9 ∧ (2 ≤ n → m ≤ 8) ∧ (3 ≤ n → m ≤ 7) ∧
      (4 ≤ n → n ≤ 5 → m ≤ 3)
  mixedFiveFree : ∀ c p, p ∈ mixed P → K.chosen c p = 5 →
    K.free c p = 2 * K.opposite c p
  exposedFree : ∀ c p, p ∈ P c → exposed P p →
    K.free c p + 5 * K.chosen c p ≤ 74
  exposedForeign : ∀ c p, p ∈ P c → exposed P p →
    2 * K.chosen c p + K.opposite c p + 2 * K.opposite (!c) p ≤ 29

theorem Caps.reindex {K : Counts} {P : Bool → Finset Mask}
    (h : Caps K P) (E : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4))
    (hE : ∀ p i, E (maskFlip p i) = maskFlip (E p) (σ i)) :
    Caps (K.reindex E σ) (fun c => (P c).map E.toEmbedding) := by
  let L (c : Bool) := (P c).map E.toEmbedding
  have hback (p : Mask) (i : Fin 4) :
      E.symm (maskFlip p i) = maskFlip (E.symm p) (σ.symm i) := by
    apply E.injective
    rw [E.apply_symm_apply, hE, σ.apply_symm_apply, E.apply_symm_apply]
  have hpure (c : Bool) (p : Mask) : p ∈ L c ↔ E.symm p ∈ P c := mem_map_equiv
  have hmixed (p : Mask) : p ∈ mixed L ↔ E.symm p ∈ mixed P := by
    simp only [mixed, mem_sdiff, mem_univ, true_and, mem_union, hpure]
  have hexposed (p : Mask) : exposed L p → exposed P (E.symm p) := by
    rintro ⟨i, hi⟩
    refine ⟨σ.symm i, ?_⟩
    rw [← hback]
    exact (hmixed _).mp hi
  refine {
    variable_caps := fun c p => h.variable_caps c (E.symm p)
    direction_upper := h.direction_upper
    edge_upper := fun c p i => h.edge_upper c (E.symm p) (σ.symm i)
    edge_other_source := fun c p i => h.edge_other_source c (E.symm p) (σ.symm i)
    edge_other_target := ?_
    crossChosen := ?_
    crossOpposite := ?_
    mixedOpposite := fun c p hp => h.mixedOpposite c (E.symm p) ((hmixed p).mp hp)
    mixedFiveFree := fun c p hp => h.mixedFiveFree c (E.symm p) ((hmixed p).mp hp)
    exposedFree := fun c p hp he => h.exposedFree c (E.symm p) ((hpure c p).mp hp) (hexposed p he)
    exposedForeign := fun c p hp he => h.exposedForeign c (E.symm p) ((hpure c p).mp hp)
      (hexposed p he) }
  · intro c p i
    simpa only [Counts.reindex, hback] using h.edge_other_target c (E.symm p) (σ.symm i)
  · intro c p i
    simpa only [Counts.reindex, hback] using h.crossChosen c (E.symm p) (σ.symm i)
  · intro c p i
    simpa only [Counts.reindex, hback] using h.crossOpposite c (E.symm p) (σ.symm i)

theorem Caps.swapColours {K : Counts} {P : Bool → Finset Mask} (h : Caps K P) :
    Caps K.swapColours (fun c => P (!c)) := by
  have hm : mixed (fun c => P (!c)) = mixed P := by
    simp only [mixed, Bool.not_false, Bool.not_true, union_comm]
  have he (p : Mask) : exposed (fun c => P (!c)) p = exposed P p := by
    unfold exposed
    rw [hm]
  refine {
    variable_caps := fun c p => h.variable_caps (!c) p
    direction_upper := fun c => h.direction_upper (!c)
    edge_upper := fun c p i => h.edge_upper (!c) p i
    edge_other_source := fun c p i => h.edge_other_source (!c) p i
    edge_other_target := fun c p i => h.edge_other_target (!c) p i
    crossChosen := fun c p i => h.crossChosen (!c) p i
    crossOpposite := fun c p i => h.crossOpposite (!c) p i
    mixedOpposite := fun c p hp => h.mixedOpposite (!c) p (hm ▸ hp)
    mixedFiveFree := fun c p hp => h.mixedFiveFree (!c) p (hm ▸ hp)
    exposedFree := fun c p hp hE => h.exposedFree (!c) p hp (he p ▸ hE)
    exposedForeign := fun c p hp hE => h.exposedForeign (!c) p hp (he p ▸ hE) }

open Classical in
theorem of_geometry {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hC : ∀ x ∈ C, (directions C x).card = 3)
    (hD : ∀ x ∈ D, (directions D x).card = 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hm : ∀ p ∈ mixed (pureMasks C D b g), (bank C g b (cubeMask p)).Nonempty ∧
      (bank D g b (cubeMask p)).Nonempty)
    (ha : Admissible (counts C D b e g) (pureMasks C D b g) false)
    (hb : ProbeBounds (counts C D b e g)) :
    Caps (counts C D b e g) (pureMasks C D b g) := by
  have hother (c : Bool) (p : Mask) (hp : p ∈ mixed (pureMasks C D b g)) :
      (bank (component C D (!c)) g b (cubeMask p)).Nonempty := by
    cases c
    · exact (hm p hp).2
    · exact (hm p hp).1
  have hexposed (c : Bool) (p : Mask) (hp : p ∈ pureMasks C D b g c)
      (he : exposed (pureMasks C D b g) p) :
      let K := counts C D b e g
      K.free c p + 5 * K.chosen c p ≤ 74 ∧
        2 * K.chosen c p + K.opposite c p + 2 * K.opposite (!c) p ≤ 29 := by
    obtain ⟨i, hi⟩ := he
    exact exposed_free_and_foreign_caps hcover hsep hC hD hc hd hj hk hjk hmissing c p hp i
      (hother c _ hi) (ha.total_cap p) (ha.exposed_pure c p hp ⟨i, hi⟩).1
  exact {
    toProbeBounds := hb
    crossChosen := fun c p i => (transverse_cross_colour_caps hcover hsep hj hk hmissing c p i).1
    crossOpposite := fun c p i => (transverse_cross_colour_caps hcover hsep hj hk hmissing c p i).2
    mixedOpposite := fun c p hp => mixed_receiver_caps hcover hsep hinside hC hD c p
      (hm p hp).1 (hm p hp).2
    mixedFiveFree := fun c p hp h5 =>
      mixed_five_free_eq hcover hsep hinside hC hD c p (hother c p hp) h5
    exposedFree := fun c p hp he => (hexposed c p hp he).1
    exposedForeign := fun c p hp he => (hexposed c p hp he).2 }

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DisconnectedProfileCaps
