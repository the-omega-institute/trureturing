/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9UniqueEdgeGeometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The unique edge forces sparse monochromatic interiors and a sparse mixed neighbourhood. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9BichromaticTransversePaths
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureFibreBudget
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-! Geometry of a unique opposite-colour pure edge in the transverse four-cube.
This supplies the geometric steps of Sections 3.1, 3.3 and 3.4 of the assigned
opposite-edge argument.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges

open Finset
open BalancedCriticalSpectrum (Q flip_adj)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeGirth (adjacent_exists_flip flip_comm)
open BalancedCubeComponentBoundary (flip_injective)
open Q9MonochromaticProfiles (Mask maskFlip normalizeAt cubeMask star)
open private closedPattern from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private two_closed_patterns_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
open private cross_far_card_add_le_five two_common_neighbours from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9BichromaticTransversePaths
open private translate translate_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.Translation.HuangTranslationObstruction
open private translation relabel relabel_flip relabel_zero encode_flip star_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-- The two orientations of `uv` are the only pure edges joining different colours. -/
structure UniqueOppositeEdge (P : Finset (Q 4)) (colour : Q 4 → Bool) (u v : Q 4) : Prop where
  left_mem : u ∈ P
  right_mem : v ∈ P
  adj : hammingDist u v = 1
  opposite : colour u ≠ colour v
  unique {p q : Q 4} : p ∈ P → q ∈ P → hammingDist p q = 1 → colour p ≠ colour q →
    (p = u ∧ q = v) ∨ (p = v ∧ q = u)

/-- Either endpoint can be used as the first endpoint of the unique edge. -/
theorem UniqueOppositeEdge.symm {P : Finset (Q 4)} {colour : Q 4 → Bool}
    {u v : Q 4} (h : UniqueOppositeEdge P colour u v) : UniqueOppositeEdge P colour v u :=
  ⟨h.right_mem, h.left_mem, (hammingDist_comm v u).trans h.adj, Ne.symm h.opposite,
    fun {p q} hp hq hd hc => (h.unique (p := p) (q := q) hp hq hd hc).symm⟩

private theorem closedPattern_subset_iff {P : Finset (Q 4)} {z : Q 4} :
    closedPattern z ⊆ P ↔ z ∈ interiors P := by
  rw [interiors, mem_filter]
  constructor
  · intro h
    exact ⟨h (mem_insert_self _ _),
      fun i => h (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))⟩
  · rintro ⟨hz, hflip⟩ p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hz
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact hflip i

private theorem off_edge_card {P : Finset (Q 4)} {colour : Q 4 → Bool}
    {u v : Q 4} (h : UniqueOppositeEdge P colour u v) (hP : P.card = 8) :
    (P \ {u, v}).card = 6 := by
  have hsub : ({u, v} : Finset (Q 4)) ⊆ P :=
    insert_subset h.left_mem (singleton_subset_iff.mpr h.right_mem)
  have huv : u ≠ v := fun he => h.opposite (congrArg colour he)
  rw [card_sdiff_of_subset hsub, hP, card_pair huv]

private theorem colour_eq_of_off_edge {P : Finset (Q 4)} {colour : Q 4 → Bool}
    {u v z w : Q 4} (h : UniqueOppositeEdge P colour u v)
    (hz : z ∈ P \ {u, v}) (hw : w ∈ P) (hzw : hammingDist z w = 1) :
    colour z = colour w := by
  by_contra hne
  obtain ⟨hzP, hzE⟩ := mem_sdiff.mp hz
  rcases h.unique hzP hw hzw hne with ⟨hzu, _⟩ | ⟨hzv, _⟩
  · exact hzE (mem_insert.mpr (Or.inl hzu))
  · exact hzE (mem_insert_of_mem (mem_singleton.mpr hzv))

private theorem left_not_mem_closedPattern {P : Finset (Q 4)} {colour : Q 4 → Bool}
    {u v z : Q 4} (h : UniqueOppositeEdge P colour u v)
    (hz : z ∈ P \ {u, v}) (hstar : closedPattern z ⊆ P) : u ∉ closedPattern z := by
  intro hu
  have hzu : z ≠ u := fun he => (mem_sdiff.mp hz).2 (by simp [he])
  have hzv : z ≠ v := fun he => (mem_sdiff.mp hz).2 (by simp [he])
  rcases mem_insert.mp hu with huz | hu
  · exact hzu huz.symm
  obtain ⟨i, _, hi⟩ := mem_image.mp hu
  obtain ⟨j, hj⟩ := adjacent_exists_flip (n := 4) (x := u) (y := v) h.adj
  have hij : i ≠ j := by
    rintro rfl
    exact hzv (by rw [hj, ← hi, BalancedCriticalSpectrum.flip_flip])
  let w := flip z j
  have hwP : w ∈ P := hstar (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))
  have hwv : hammingDist w v = 1 := by
    rw [hj, ← hi, flip_comm z i j]
    exact flip_adj w i
  have hwu : w ≠ u := fun he => hij ((flip_injective z (he.trans hi.symm)).symm)
  have hzuColour : colour z = colour u := by
    apply colour_eq_of_off_edge h hz h.left_mem
    rw [← hi]
    exact flip_adj z i
  have hzwColour : colour z = colour w := colour_eq_of_off_edge h hz hwP (flip_adj z j)
  have hwvColour : colour w ≠ colour v :=
    fun he => h.opposite (hzuColour.symm.trans (hzwColour.trans he))
  rcases h.unique hwP h.right_mem hwv hwvColour with ⟨he, _⟩ | ⟨_, he⟩
  · exact hwu he
  · exact h.opposite (congrArg colour he.symm)

/-- Every off-edge pure interior has a monochromatic closed star contained in
the off-edge pure set. -/
theorem unique_opposite_edge_closed_star {P : Finset (Q 4)} {colour : Q 4 → Bool}
    {u v z : Q 4} (h : UniqueOppositeEdge P colour u v)
    (hz : z ∈ interiors P \ {u, v}) :
    closedPattern z ⊆ P \ {u, v} ∧ ∀ w ∈ closedPattern z, colour w = colour z := by
  obtain ⟨hzI, hzE⟩ := mem_sdiff.mp hz
  have hstar : closedPattern z ⊆ P := closedPattern_subset_iff.mpr hzI
  have hzP : z ∈ P \ {u, v} := mem_sdiff.mpr ⟨(mem_filter.mp hzI).1, hzE⟩
  have hu := left_not_mem_closedPattern h hzP hstar
  have hv := left_not_mem_closedPattern h.symm
    (show z ∈ P \ {v, u} by
      rw [show ({v, u} : Finset (Q 4)) = {u, v} from insert_comm v u ∅]
      exact hzP) hstar
  constructor
  · intro w hw
    refine mem_sdiff.mpr ⟨hstar hw, ?_⟩
    rintro hwE
    rcases mem_insert.mp hwE with rfl | hwV
    · exact hu hw
    · rcases mem_singleton.mp hwV with rfl
      exact hv hw
  · intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · rfl
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hw
      exact (colour_eq_of_off_edge h hzP ((mem_filter.mp hzI).2 i) (flip_adj z i)).symm

/-- Two off-edge closed stars would occupy at least eight off-edge pure vertices. -/
theorem off_edge_interior_card_le_one {P : Finset (Q 4)} {colour : Q 4 → Bool}
    {u v : Q 4} (h : UniqueOppositeEdge P colour u v) (hP : P.card = 8) :
    (interiors P \ {u, v}).card ≤ 1 := by
  apply card_le_one.mpr
  intro z hz w hw
  by_contra hzw
  have hlower := two_closed_patterns_card z w hzw
  have hupper := card_le_card (union_subset
    (unique_opposite_edge_closed_star h hz).1 (unique_opposite_edge_closed_star h hw).1)
  rw [off_edge_card h hP] at hupper
  omega

/-- When both colours survive off the edge and the off-edge pure set has no
interior in `P`, a cross-colour distance-two pair has a mixed midpoint. -/
theorem exists_off_edge_opposite_two_step {P : Finset (Q 4)} {colour : Q 4 → Bool}
    {u v : Q 4} (h : UniqueOppositeEdge P colour u v) (hP : P.card = 8)
    (hnoInterior : ∀ z ∈ P \ {u, v}, z ∉ interiors P)
    (hleft : ∃ x ∈ P \ {u, v}, colour x = colour u)
    (hright : ∃ y ∈ P \ {u, v}, colour y ≠ colour u) :
    ∃ x y r : Q 4, x ∈ P \ {u, v} ∧ y ∈ P \ {u, v} ∧
      colour x = colour u ∧ colour y ≠ colour u ∧ hammingDist x y = 2 ∧
      r ∉ P ∧ hammingDist x r = 1 ∧ hammingDist r y = 1 := by
  let R := P \ {u, v}
  let A := R.filter (fun x => colour x = colour u)
  let B := R.filter (fun x => colour x ≠ colour u)
  have hA : 0 < A.card := by
    obtain ⟨x, hx, hc⟩ := hleft
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hc⟩⟩
  have hB : 0 < B.card := by
    obtain ⟨y, hy, hc⟩ := hright
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hc⟩⟩
  have hcount : A.card + B.card = 6 :=
    (card_filter_add_card_filter_not (s := R) (fun x => colour x = colour u)).trans
      (off_edge_card h hP)
  have hstar (z : Q 4) (hz : closedPattern z ⊆ A ∪ B) : False := by
    have hsub : closedPattern z ⊆ R :=
      hz.trans (union_subset (filter_subset _ _) (filter_subset _ _))
    exact hnoInterior z (hsub (mem_insert_self _ _))
      (closedPattern_subset_iff.mp (hsub.trans sdiff_subset))
  have hpair : ∃ x ∈ A, ∃ y ∈ B, hammingDist x y = 2 := by
    by_contra hnone
    have hfar (x : Q 4) (hx : x ∈ A) (y : Q 4) (hy : y ∈ B) :
        3 ≤ hammingDist x y := by
      obtain ⟨hxR, hxC⟩ := mem_filter.mp hx
      obtain ⟨hyR, hyC⟩ := mem_filter.mp hy
      have hne : colour x ≠ colour y := fun he => hyC (he.symm.trans hxC)
      have hpos := hammingDist_pos.mpr (fun he => hne (congrArg colour he))
      have hnotOne : hammingDist x y ≠ 1 := fun hd =>
        hne (colour_eq_of_off_edge h hxR (mem_sdiff.mp hyR).1 hd)
      have hnotTwo : hammingDist x y ≠ 2 := fun hd => hnone ⟨x, hx, y, hy, hd⟩
      omega
    have hbound := cross_far_card_add_le_five hA hB hfar hstar
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := hpair
  obtain ⟨hxR, hxC⟩ := mem_filter.mp hx
  obtain ⟨hyR, hyC⟩ := mem_filter.mp hy
  obtain ⟨r, _, _, ⟨hxr, hry⟩, _⟩ := two_common_neighbours hxy
  refine ⟨x, y, r, hxR, hyR, hxC, hyC, hxy, ?_, hxr, hry⟩
  intro hr
  have hxc := colour_eq_of_off_edge h hxR hr hxr
  have hyc := colour_eq_of_off_edge h hyR hr ((hammingDist_comm y r).trans hry)
  exact hyC (hyc.trans (hxc.symm.trans hxC))

private def maskClosed (x : Mask) : Finset Mask :=
  insert x (univ.image (maskFlip x))

private def availableMasks (x y : Mask) : Finset Mask :=
  (univ \ star) \ (maskClosed x ∪ maskClosed y)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- A proposed pair of sparse vertices leaves at most six high masks.
-- Whenever it leaves six, those six contain a full closed star.
private theorem availableMasks_bound :
    ∀ x y : Mask, x ≠ 0 → y ≠ 0 → x ≠ y →
      (availableMasks x y).card < 6 ∨
        ((availableMasks x y).card = 6 ∧ ∃ z : Mask, maskClosed z ⊆ availableMasks x y) := by
  intro x
  fin_cases x <;> decide

private theorem normalizeAt_flip (u : Q 4) (σ : Equiv.Perm (Fin 4)) (x : Q 4) (i : Fin 4) :
    normalizeAt u σ (flip x i) = maskFlip (normalizeAt u σ x) (σ i) := by
  change relabel σ (cubeMask.symm (translate u (flip x i))) =
    maskFlip (relabel σ (cubeMask.symm (translate u x))) (σ i)
  rw [translate_flip, encode_flip, relabel_flip]

private theorem normalizeAt_self (u : Q 4) (σ : Equiv.Perm (Fin 4)) :
    normalizeAt u σ u = 0 := by
  have hzero : cubeMask.symm (translate u u) = 0 := by
    apply cubeMask.injective
    rw [Equiv.apply_symm_apply]
    funext i
    change Bool.xor (u i) (u i) = (0 : ℕ).testBit i.val
    cases u i <;> simp
  change relabel σ (cubeMask.symm (translate u u)) = 0
  rw [hzero, relabel_zero]

private theorem map_closedPattern (u : Q 4) (σ : Equiv.Perm (Fin 4)) (x : Q 4) :
    (closedPattern x).map (normalizeAt u σ).toEmbedding = maskClosed (normalizeAt u σ x) := by
  rw [closedPattern, maskClosed, map_insert]
  apply congrArg (insert (normalizeAt u σ x))
  ext q
  simp only [mem_map, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨σ i, (normalizeAt_flip u σ x i).symm.trans hi⟩
  · rintro ⟨i, rfl⟩
    refine ⟨flip x (σ.symm i), ⟨σ.symm i, rfl⟩, ?_⟩
    change normalizeAt u σ (flip x (σ.symm i)) = _
    rw [normalizeAt_flip, σ.apply_symm_apply]

/-- In the `1 + 7` layout with no off-edge pure interior, at most one mixed
vertex has no neighbour in the six pure vertices off the edge. -/
theorem single_minority_sparse_mixed_neighbours {P : Finset (Q 4)} {colour : Q 4 → Bool}
    {u v : Q 4} (h : UniqueOppositeEdge P colour u v) (hP : P.card = 8)
    (hminority : ∀ p ∈ P, p ≠ u → colour p ≠ colour u)
    (hnoInterior : ∀ z ∈ P \ {u, v}, z ∉ interiors P) :
    ((univ \ P).filter fun x => ∀ i : Fin 4, flip x i ∉ P \ {u, v}).card ≤ 1 := by
  let R := P \ {u, v}
  -- The mask bound is invariant under relabelling the axes.
  let e := normalizeAt u (Equiv.refl (Fin 4))
  let S := R.map e.toEmbedding
  have hu : e u = 0 := normalizeAt_self u _
  have hmap (x p : Q 4) : e p ∈ maskClosed (e x) ↔ p ∈ closedPattern x := by
    have he : (closedPattern x).map e.toEmbedding = maskClosed (e x) :=
      map_closedPattern u (Equiv.refl (Fin 4)) x
    rw [← he, mem_map_equiv, e.symm_apply_apply]
  have hS : S.card = 6 := (card_map e.toEmbedding).trans (off_edge_card h hP)
  have hhigh : S ⊆ univ \ star := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_map.mp ha
    have hpU : p ≠ u := fun he => (mem_sdiff.mp hp).2 (by simp [he])
    have hpC := hminority p (mem_sdiff.mp hp).1 hpU
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    change e p ∉ star
    rw [show star = maskClosed 0 from star_eq, ← hu, hmap]
    intro hpstar
    rcases mem_insert.mp hpstar with he | hpstep
    · exact hpU he
    · obtain ⟨i, _, hi⟩ := mem_image.mp hpstep
      have hup : hammingDist u p = 1 := by
        rw [← hi]
        exact flip_adj u i
      exact hpC (colour_eq_of_off_edge h hp h.left_mem ((hammingDist_comm p u).trans hup))
  have hnonzero {x : Q 4} (hx : x ∉ P) : e x ≠ 0 := by
    intro he
    have hxu : x = u := e.injective (he.trans hu.symm)
    exact hx (hxu.symm ▸ h.left_mem)
  have hav (x : Q 4) (hx : x ∉ P) (hsteps : ∀ i : Fin 4, flip x i ∉ R)
      (p : Q 4) (hp : p ∈ R) : e p ∉ maskClosed (e x) := by
    rw [hmap]
    intro hpstar
    rcases mem_insert.mp hpstar with rfl | hpstep
    · exact hx (mem_sdiff.mp hp).1
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hpstep
      exact hsteps i hp
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  obtain ⟨hxM, hxstep⟩ := mem_filter.mp hx
  obtain ⟨hyM, hystep⟩ := mem_filter.mp hy
  have hxP := (mem_sdiff.mp hxM).2
  have hyP := (mem_sdiff.mp hyM).2
  have hsub : S ⊆ availableMasks (e x) (e y) := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_map.mp ha
    refine mem_sdiff.mpr ⟨hhigh ha, ?_⟩
    intro hmem
    exact (mem_union.mp hmem).elim (hav x hxP hxstep p hp) (hav y hyP hystep p hp)
  have hcard := card_le_card hsub
  rcases availableMasks_bound (e x) (e y) (hnonzero hxP) (hnonzero hyP) (e.injective.ne hxy) with
    hsmall | ⟨hSix, z, hz⟩
  · omega
  · have heq : S = availableMasks (e x) (e y) :=
      eq_of_subset_of_card_le hsub (by omega)
    rw [← heq] at hz
    have hstar : closedPattern (e.symm z) ⊆ R := by
      intro p hp
      have hmem : e p ∈ maskClosed z := by
        simpa only [Equiv.apply_symm_apply] using (hmap (e.symm z) p).mpr hp
      have hpS : e p ∈ S := hz hmem
      change e p ∈ R.map e.toEmbedding at hpS
      simpa only [mem_map_equiv, Equiv.symm_apply_apply] using hpS
    exact hnoInterior _ (hstar (mem_insert_self _ _))
      (closedPattern_subset_iff.mp (hstar.trans sdiff_subset))

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges
