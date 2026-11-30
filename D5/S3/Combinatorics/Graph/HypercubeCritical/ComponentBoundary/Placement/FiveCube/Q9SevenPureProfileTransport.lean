/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SevenPureProfileTransport
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A transverse cube symmetry preserves the admissible two-colour incidence profiles. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SevenPureNumericalProfile

/-! Transverse coordinate changes preserve the geometry represented by the integer profile. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureNumericalProfile

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)

def Counts.reindex (K : Counts) (E : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4)) : Counts where
  chosen c p := K.chosen c (E.symm p)
  opposite c p := K.opposite c (E.symm p)
  free c p := K.free c (E.symm p)
  transverse c p i := K.transverse c (E.symm p) (σ.symm i)
  direction := K.direction

/-- Reindexing both colours and the edge directions preserves all incidence
and occupancy restrictions used by the seven-pure contradiction. -/
theorem Admissible.reindex {K : Counts} {layout : Bool → Finset Mask}
    {requireUniqueExposure : Bool}
    (h : Admissible K layout requireUniqueExposure) (E : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4))
    (hE : ∀ p i, E (maskFlip p i) = maskFlip (E p) (σ i)) :
    Admissible (K.reindex E σ) (fun c => (layout c).map E.toEmbedding) requireUniqueExposure := by
  let L (c : Bool) := (layout c).map E.toEmbedding
  let K' := K.reindex E σ
  change Admissible K' L requireUniqueExposure
  have flip_symm (p : Mask) (i : Fin 4) :
      E.symm (maskFlip p i) = maskFlip (E.symm p) (σ.symm i) := by
    apply E.injective
    rw [E.apply_symm_apply, hE, E.apply_symm_apply, σ.apply_symm_apply]
  have pure_mem (c : Bool) (p : Mask) : p ∈ L c ↔ E.symm p ∈ layout c :=
    mem_map_equiv
  have mixed_mem (p : Mask) : p ∈ mixed L ↔ E.symm p ∈ mixed layout := by
    simp only [mixed, mem_sdiff, mem_univ, true_and, mem_union, pure_mem]
  have flip_mixed (p : Mask) (i : Fin 4) :
      maskFlip p i ∈ mixed L ↔ maskFlip (E.symm p) (σ.symm i) ∈ mixed layout := by
    rw [mixed_mem, flip_symm]
  have exposed_iff (p : Mask) : exposed L p ↔ exposed layout (E.symm p) := by
    simp only [exposed, flip_mixed]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨σ.symm i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨σ i, by simpa only [σ.symm_apply_apply] using hi⟩
  have large_iff (c : Bool) (p : Mask) :
      K'.largeExposure L c p ↔ K.largeExposure layout c (E.symm p) := by
    simp only [Counts.largeExposure, pure_mem, flip_mixed, K', Counts.reindex, flip_symm]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨i, h₁, h₂⟩
      exact ⟨σ.symm i, h₁, h₂⟩
    · rintro ⟨i, h₁, h₂⟩
      exact ⟨σ i, by simpa only [σ.symm_apply_apply] using h₁,
        by simpa only [σ.symm_apply_apply] using h₂⟩
  have joint (p : Mask) : K'.joint p = K.joint (E.symm p) := rfl
  have total (p : Mask) : K'.total p = K.total (E.symm p) := rfl
  have sum_masks (f : Mask → ℕ) :
      (∑ p : Mask, f (E.symm p)) = ∑ p : Mask, f p :=
    Fintype.sum_equiv E.symm _ f (fun _ => rfl)
  have sum_axes (f : Fin 4 → ℕ) :
      (∑ i : Fin 4, f (σ.symm i)) = ∑ i : Fin 4, f i :=
    Fintype.sum_equiv σ.symm _ f (fun _ => rfl)
  refine {
    direction_lower := h.direction_lower
    direction_sum := h.direction_sum
    chosen_sum := fun c => (sum_masks (K.chosen c)).trans (h.chosen_sum c)
    opposite_sum := fun c => (sum_masks (K.opposite c)).trans (h.opposite_sum c)
    free_sum := fun c => (sum_masks (K.free c)).trans (h.free_sum c)
    transverse_sum := fun c i =>
      (sum_masks (fun p => K.transverse c p (σ.symm i))).trans (h.transverse_sum c (σ.symm i))
    chosen_degree := ?_
    opposite_degree := ?_
    edge_source := fun c p i => h.edge_source c (E.symm p) (σ.symm i)
    edge_target := fun c p i => by
      simpa only [K', Counts.reindex, flip_symm] using h.edge_target c (E.symm p) (σ.symm i)
    edge_overlap := fun c p i => by
      simpa only [K', Counts.reindex, flip_symm] using h.edge_overlap c (E.symm p) (σ.symm i)
    pure_empty := fun c p hp => h.pure_empty c _ ((pure_mem c p).mp hp)
    pure_positive := fun c p hp => h.pure_positive c _ ((pure_mem c p).mp hp)
    mixed_positive := fun c p hp => h.mixed_positive c _ ((mixed_mem p).mp hp)
    total_cap := fun p => h.total_cap (E.symm p)
    mixed_cap := fun p hp => h.mixed_cap _ ((mixed_mem p).mp hp)
    mixed_five_free := fun c p hp h5 =>
      h.mixed_five_free c (E.symm p) ((mixed_mem p).mp hp) h5
    exposed_pure := fun c p hp he =>
      h.exposed_pure c _ ((pure_mem c p).mp hp) ((exposed_iff p).mp he)
    interior_pure := fun c p hp he =>
      h.interior_pure c _ ((pure_mem c p).mp hp) (fun hx => he ((exposed_iff p).mpr hx))
    large_pure := fun c p hp => h.large_pure c _ ((large_iff c p).mp hp)
    one_large := by
      cases requireUniqueExposure
      · exact True.intro
      · intro c d p q hp hq
        have hone := h.one_large
        exact E.symm.injective (hone c d _ _ ((large_iff c p).mp hp) ((large_iff d q).mp hq))
    absent_opposite := ?_
    midpoint_cap := ?_ }
  · intro c p
    change K.free c (E.symm p) + (∑ i : Fin 4, K.transverse c (E.symm p) (σ.symm i)) = _
    rw [sum_axes (K.transverse c (E.symm p))]
    exact h.chosen_degree c (E.symm p)
  · intro c p
    change K.free c (E.symm p) +
      (∑ i : Fin 4, K.transverse c (E.symm (maskFlip p i)) (σ.symm i)) = _
    simp_rw [flip_symm]
    rw [sum_axes (fun i => K.transverse c (maskFlip (E.symm p) i) i)]
    exact h.opposite_degree c (E.symm p)
  · intro c p hp hcard
    let old := (univ : Finset (Fin 4)).filter (fun i => maskFlip (E.symm p) i ∈ mixed layout)
    let new := (univ : Finset (Fin 4)).filter (fun i => maskFlip p i ∈ mixed L)
    have hmap : new.map σ.symm.toEmbedding = old := by
      ext i
      simp only [old, new, mem_map_equiv, Equiv.symm_symm, mem_filter, mem_univ,
        true_and, flip_mixed, σ.symm_apply_apply]
    have ht : old.card ≤ 2 := by rw [← hmap, card_map]; exact hcard
    exact h.absent_opposite c (E.symm p) ((pure_mem c p).mp hp) ht
  · intro p hp q hq r hr hi hj
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj⟩ := hj
    have hi' : maskFlip (E.symm r) (σ.symm i) = E.symm p :=
      (flip_symm r i).symm.trans (congrArg E.symm hi)
    have hj' : maskFlip (E.symm r) (σ.symm j) = E.symm q :=
      (flip_symm r j).symm.trans (congrArg E.symm hj)
    exact h.midpoint_cap _ ((pure_mem false p).mp hp) _ ((pure_mem true q).mp hq)
      _ ((mixed_mem r).mp hr) ⟨σ.symm i, hi'⟩ ⟨σ.symm j, hj'⟩


/-- Exchange the colours without changing the underlying transverse cube. -/
def Counts.swapColours (K : Counts) : Counts where
  chosen c := K.chosen (!c)
  opposite c := K.opposite (!c)
  free c := K.free (!c)
  transverse c := K.transverse (!c)
  direction c := K.direction (!c)

/-- The profile constraints have no preferred colour. -/
theorem Admissible.swapColours {K : Counts} {pure : Bool → Finset Mask}
    {requireUniqueExposure : Bool} (h : Admissible K pure requireUniqueExposure) :
    Admissible K.swapColours (fun c => pure (!c)) requireUniqueExposure := by
  let L (c : Bool) := pure (!c)
  let T := K.swapColours
  change Admissible T L requireUniqueExposure
  have hm : mixed L = mixed pure := by
    simp [mixed, L, union_comm]
  have hex (p : Mask) : exposed L p ↔ exposed pure p := by
    rw [exposed, exposed, hm]
  have htotal (p : Mask) : T.total p = K.total p := by
    simp [T, Counts.swapColours, Counts.total, Counts.totalChosen, Counts.totalOpposite, Nat.add_comm]
  have hjoint (p : Mask) : T.joint p = K.joint p := by
    unfold Counts.joint
    rw [htotal]
    simp [T, Counts.swapColours, Counts.totalChosen, Nat.add_comm]
  have hlarge (c : Bool) (p : Mask) : T.largeExposure L c p ↔ K.largeExposure pure (!c) p := by
    simp [Counts.largeExposure, L, T, Counts.swapColours, hm]
  refine {
    direction_lower := fun c => h.direction_lower (!c)
    direction_sum := ?_
    chosen_sum := fun c => h.chosen_sum (!c)
    opposite_sum := fun c => h.opposite_sum (!c)
    free_sum := fun c => h.free_sum (!c)
    transverse_sum := fun c i => h.transverse_sum (!c) i
    chosen_degree := fun c p => h.chosen_degree (!c) p
    opposite_degree := fun c p => h.opposite_degree (!c) p
    edge_source := fun c p i => h.edge_source (!c) p i
    edge_target := fun c p i => h.edge_target (!c) p i
    edge_overlap := fun c p i => h.edge_overlap (!c) p i
    pure_empty := fun c p hp => h.pure_empty (!c) p hp
    pure_positive := fun c p hp => h.pure_positive (!c) p hp
    mixed_positive := fun c p hp => h.mixed_positive (!c) p (hm ▸ hp)
    total_cap := fun p => (htotal p).trans_le (h.total_cap p)
    mixed_cap := ?_
    mixed_five_free := fun c p hp h5 => h.mixed_five_free (!c) p (hm ▸ hp) h5
    exposed_pure := ?_
    interior_pure := ?_
    large_pure := fun c p hp => h.large_pure (!c) p ((hlarge c p).mp hp)
    one_large := by
      cases requireUniqueExposure
      · exact True.intro
      · intro c d p q hp hq
        have hone := h.one_large
        exact hone (!c) (!d) p q ((hlarge c p).mp hp) ((hlarge d q).mp hq)
    absent_opposite := ?_
    midpoint_cap := ?_ }
  · simpa [T, Counts.swapColours, Nat.add_comm] using h.direction_sum
  · intro p hp
    obtain ⟨hj, hs, ha, hb, hab, hba⟩ := h.mixed_cap p (hm ▸ hp)
    refine ⟨(hjoint p).trans_le hj, ?_, hb, ha, hba, hab⟩
    simpa [T, Counts.swapColours, Counts.totalChosen, Nat.add_comm] using hs
  · intro c p hp he
    obtain ⟨hj, hc⟩ := h.exposed_pure (!c) p hp ((hex p).mp he)
    exact ⟨(hjoint p).trans_le hj, hc⟩
  · intro c p hp he
    exact (hjoint p).trans_le (h.interior_pure (!c) p hp (fun hx => he ((hex p).mpr hx)))
  · intro c p hp hc
    rw [hm] at hc
    exact h.absent_opposite (!c) p hp hc
  · intro p hp q hq r hr hpr hqr
    obtain ⟨hb, hj⟩ := h.midpoint_cap q hq p hp r (hm ▸ hr) hqr hpr
    refine ⟨?_, ?_⟩
    · simpa [T, Counts.swapColours, Counts.totalOpposite, Nat.add_comm]
        using hb
    · rw [hjoint, hjoint, hjoint]
      omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureNumericalProfile
