/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9UniqueEdgeGeometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The unique edge forces sparse monochromatic interiors and a sparse mixed neighbourhood. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9BichromaticTransversePaths
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureFibreBudget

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
open private closedPattern closedPattern_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private two_closed_patterns_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
open private antipode far_iff_mem_antipode_star cross_far_card_add_le_five two_common_neighbours from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9BichromaticTransversePaths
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

private theorem mem_closed_iff {x y : Q 4} : y ∈ closedPattern x ↔ hammingDist x y ≤ 1 := by
  constructor
  · intro h
    rcases mem_insert.mp h with rfl | h
    · simp
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact (show hammingDist x (flip x i) = 1 from flip_adj x i).le
  · intro h
    by_cases he : y = x
    · exact mem_insert.mpr (Or.inl he)
    · have hne := hammingDist_pos.mpr (Ne.symm he)
      obtain ⟨i, rfl⟩ := adjacent_exists_flip (show hammingDist x y = 1 by omega)
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

open Classical in
/-- The coordinatewise majority lies in every closed star of three distinct
centres at pairwise distance at most two. -/
private theorem common_closed_neighbour {x y z : Q 4}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy2 : hammingDist x y ≤ 2) (hxz2 : hammingDist x z ≤ 2)
    (hyz2 : hammingDist y z ≤ 2) :
    ∃ w ∈ closedPattern x ∩ closedPattern y, w ∈ closedPattern z := by
  let w : Q 4 := fun i => if x i = y i then x i else z i
  have hCount (p q : Q 4)
      (he : ∀ i : Fin 4, p i ≠ q i ↔ p i ≠ w i ∨ q i ≠ w i)
      (hd : ∀ i : Fin 4, p i ≠ w i → q i = w i) :
      hammingDist p q = hammingDist p w + hammingDist q w := by
    unfold hammingDist
    rw [show univ.filter (fun i => p i ≠ q i) =
      univ.filter (fun i => p i ≠ w i) ∪ univ.filter (fun i => q i ≠ w i) by
        ext i
        simpa only [mem_filter, mem_univ, true_and, mem_union] using he i]
    rw [card_union_of_disjoint]
    exact disjoint_left.mpr fun i hi hj => (mem_filter.mp hj).2 (hd i (mem_filter.mp hi).2)
  have hxyEq : hammingDist x y = hammingDist x w + hammingDist y w := by
    apply hCount <;> intro i <;> cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp [w, hx, hy, hz]
  have hxzEq : hammingDist x z = hammingDist x w + hammingDist z w := by
    apply hCount <;> intro i <;> cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp [w, hx, hy, hz]
  have hyzEq : hammingDist y z = hammingDist y w + hammingDist z w := by
    apply hCount <;> intro i <;> cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp [w, hx, hy, hz]
  have hxy1 := hammingDist_pos.mpr hxy
  have hxz1 := hammingDist_pos.mpr hxz
  have hyz1 := hammingDist_pos.mpr hyz
  exact ⟨w, mem_inter.mpr ⟨mem_closed_iff.mpr (by omega), mem_closed_iff.mpr (by omega)⟩,
    mem_closed_iff.mpr (by omega)⟩

open Classical in
/-- If three distinct closed stars leave six available vertices, their
complement contains the closed star of the antipode of a common neighbour. -/
private theorem available_closed_star (u x y : Q 4) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (R : Finset (Q 4)) (hR : R.card = 6)
    (hsub : R ⊆ univ \ (closedPattern u ∪ closedPattern x ∪ closedPattern y)) :
    ∃ z, closedPattern z ⊆ R := by
  let U := closedPattern u
  let X := closedPattern x
  let Y := closedPattern y
  have hU : U.card = 5 := closedPattern_card u
  have hX : X.card = 5 := closedPattern_card x
  have hY : Y.card = 5 := closedPattern_card y
  have hComp := card_sdiff_add_card_eq_card (subset_univ (U ∪ X ∪ Y))
  have hUpper := card_le_card hsub
  change R.card ≤ (univ \ (U ∪ X ∪ Y)).card at hUpper
  rw [hR] at hUpper
  have h16 : (univ : Finset (Q 4)).card = 16 := by decide
  rw [h16] at hComp
  have hUnion : (U ∪ X ∪ Y).card ≤ 10 := by omega
  have hPair {a b : Q 4} (hn : a ≠ b) :
      (closedPattern a ∩ closedPattern b).card ≤ 2 := by
    have hUnion := two_closed_patterns_card a b hn
    have hCount := card_union_add_card_inter (closedPattern a) (closedPattern b)
    rw [closedPattern_card, closedPattern_card] at hCount
    omega
  have hUX : (U ∩ X).card ≤ 2 := hPair hux
  have hUY : (U ∩ Y).card ≤ 2 := hPair huy
  have hXY : (X ∩ Y).card ≤ 2 := hPair hxy
  have hCountUX := card_union_add_card_inter U X
  have hCountAll := card_union_add_card_inter (U ∪ X) Y
  have hCountInter := card_union_add_card_inter (U ∩ Y) (X ∩ Y)
  rw [← union_inter_distrib_right] at hCountInter
  have hDist {a b : Q 4} (h : 0 < (closedPattern a ∩ closedPattern b).card) :
      hammingDist a b ≤ 2 := by
    obtain ⟨w, hw⟩ := card_pos.mp h
    have ha := mem_closed_iff.mp (mem_inter.mp hw).1
    have hb := mem_closed_iff.mp (mem_inter.mp hw).2
    rw [hammingDist_comm b w] at hb
    have ht := hammingDist_triangle a w b
    omega
  obtain ⟨w, hw, hwY⟩ :=
    common_closed_neighbour hux huy hxy (hDist (by omega : 0 < (U ∩ X).card))
      (hDist (by omega : 0 < (U ∩ Y).card)) (hDist (by omega : 0 < (X ∩ Y).card))
  have hTriple : 0 < ((U ∩ Y) ∩ (X ∩ Y)).card :=
    card_pos.mpr ⟨w, mem_inter.mpr
      ⟨mem_inter.mpr ⟨(mem_inter.mp hw).1,hwY⟩, mem_inter.mpr ⟨(mem_inter.mp hw).2,hwY⟩⟩⟩
  have hEqual : R = univ \ (U ∪ X ∪ Y) := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨antipode w, ?_⟩
  rw [hEqual]
  intro q hq
  have hAvoid {a : Q 4} (ha : w ∈ closedPattern a) : q ∉ closedPattern a := by
    intro hqa
    have hAw := mem_closed_iff.mp ha
    have hwA : a ∈ closedPattern w := by
      apply mem_closed_iff.mpr
      rwa [hammingDist_comm]
    have hAnti : antipode (antipode w) = w := by
      funext i
      exact Bool.not_not (w i)
    have hFar : 3 ≤ hammingDist (antipode w) a :=
      (far_iff_mem_antipode_star _ _).mpr (hAnti.symm ▸ hwA)
    have hQ := mem_closed_iff.mp hq
    have hA := mem_closed_iff.mp hqa
    rw [hammingDist_comm a q] at hA
    have hTri := hammingDist_triangle (antipode w) q a
    omega
  refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
  simp only [mem_union, not_or]
  exact ⟨⟨hAvoid (mem_inter.mp hw).1, hAvoid (mem_inter.mp hw).2⟩, hAvoid hwY⟩

/-- In the singleton-colour layout without exterior interiors, at most one
mixed vertex avoids every pure vertex outside the edge. -/
theorem single_minority_sparse_mixed_neighbours {P : Finset (Q 4)} {colour : Q 4 → Bool}
    {u v : Q 4} (h : UniqueOppositeEdge P colour u v) (hP : P.card = 8)
    (hminority : ∀ p ∈ P, p ≠ u → colour p ≠ colour u)
    (hnoInterior : ∀ z ∈ P \ {u, v}, z ∉ interiors P) :
    ((univ \ P).filter fun x => ∀ i : Fin 4, flip x i ∉ P \ {u, v}).card ≤ 1 := by
  let R := P \ {u, v}
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  obtain ⟨hxM, hxstep⟩ := mem_filter.mp hx
  obtain ⟨hyM, hystep⟩ := mem_filter.mp hy
  have hxP := (mem_sdiff.mp hxM).2
  have hyP := (mem_sdiff.mp hyM).2
  have hAvoid (a : Q 4) (ha : a ∉ P) (hstep : ∀ i : Fin 4, flip a i ∉ R)
      (p : Q 4) (hp : p ∈ R) : p ∉ closedPattern a := by
    intro hpa
    rcases mem_insert.mp hpa with rfl | hpa
    · exact ha (mem_sdiff.mp hp).1
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hpa
      exact hstep i hp
  have hsub : R ⊆ univ \ (closedPattern u ∪ closedPattern x ∪ closedPattern y) := by
    intro p hp
    have hpu : p ≠ u := fun he => (mem_sdiff.mp hp).2 (by simp [he])
    have hpU : p ∉ closedPattern u := by
      intro hpstar
      rcases mem_insert.mp hpstar with he | hpstep
      · exact hpu he
      · obtain ⟨i, _, hi⟩ := mem_image.mp hpstep
        have hup : hammingDist u p = 1 := by rw [← hi]; exact flip_adj u i
        exact hminority p (mem_sdiff.mp hp).1 hpu
          (colour_eq_of_off_edge h hp h.left_mem ((hammingDist_comm p u).trans hup))
    exact mem_sdiff.mpr ⟨mem_univ _, by
      simp only [mem_union, not_or]
      exact ⟨⟨hpU, hAvoid x hxP hxstep p hp⟩, hAvoid y hyP hystep p hp⟩⟩
  obtain ⟨z, hz⟩ := available_closed_star u x y
    (fun he => hxP (he ▸ h.left_mem)) (fun he => hyP (he ▸ h.left_mem)) hxy R
    (off_edge_card h hP) hsub
  exact hnoInterior z (hz (mem_insert_self _ _)) (closedPattern_subset_iff.mp (hz.trans sdiff_subset))

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges
