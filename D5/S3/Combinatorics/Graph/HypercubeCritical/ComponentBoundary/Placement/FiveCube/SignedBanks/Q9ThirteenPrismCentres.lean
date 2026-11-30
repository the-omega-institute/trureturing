import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeLowerBound
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenPrismSymmetry

/-! Saturation of both centre banks in the Case 38 red prism. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPrismSymmetry

open Finset
open scoped Classical
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q IsBalanced directionEdges direction_edge_count)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeGirth (adjacent_exists_flip)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open SupportedEigenSaturation (selected_neighbor_card)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ChosenBankTransport (chosenSupport lift transverse)
open private balanced_subset from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeLowerBound
open private lift_transverse lift_of_project flip_lift_free flip_lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3

private def centreMasks : Finset (Q 4) := ({1, 9} : Finset Mask).map cubeMask.toEmbedding

private def leafAxes : Finset (Fin 9) := {transverse 0, transverse 1, transverse 2}

private theorem leafAxes_card : leafAxes.card = 3 := by decide +kernel

private theorem centre_flip_transverse :
    ∀ (p : Q 4) (i : Fin 4), p ∈ centreMasks → transverse i ∉ leafAxes →
      flip p i ∈ centreMasks := by
  decide +kernel

private theorem centre_flip_preserved {x : Q 9} (hx : x ∘ transverse ∈ centreMasks)
    {i : Fin 9} (hi : i ∉ leafAxes) : flip x i ∘ transverse ∈ centreMasks := by
  let u : Q 5 := x ∘ fun j : Fin 5 => j.castAdd 4
  let p : Q 4 := x ∘ transverse
  have hx' : lift u p = x := lift_of_project x
  rw [← hx']
  revert hi
  refine Fin.addCases (m := 5) (n := 4)
    (motive := fun j => j ∉ leafAxes → flip (lift u p) j ∘ transverse ∈ centreMasks)
    ?_ ?_ i
  · intro j _
    rw [flip_lift_free, lift_transverse]
    exact hx
  · intro j hj
    change transverse j ∉ leafAxes at hj
    change flip (lift u p) (transverse j) ∘ transverse ∈ centreMasks
    rw [flip_lift_transverse, lift_transverse]
    exact centre_flip_transverse p j hx hj

private theorem lower_leaf_masks :
    flip (cubeMask 1) 0 = cubeMask 0 ∧ flip (cubeMask 1) 1 = cubeMask 3 ∧
      flip (cubeMask 1) 2 = cubeMask 5 := by
  decide +kernel

private theorem upper_leaf_masks :
    flip (cubeMask 9) 0 = cubeMask 8 ∧ flip (cubeMask 9) 1 = cubeMask 11 ∧
      flip (cubeMask 9) 2 = cubeMask 13 := by
  decide +kernel

private theorem centre_leaf_iff {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hS : chosenSupport C b = prism.map cubeMask.toEmbedding)
    {x : Q 9} (hx : x ∘ transverse ∈ centreMasks) {i : Fin 9} (hi : i ∈ leafAxes) :
    flip x i ∈ C ↔ flip x (transverse 0) ∈ C := by
  let u : Q 5 := x ∘ fun j : Fin 5 => j.castAdd 4
  let p : Q 4 := x ∘ transverse
  have hx' : lift u p = x := lift_of_project x
  have hp : p ∈ ({1, 9} : Finset Mask).map cubeMask.toEmbedding := hx
  obtain ⟨m, hm, hmp⟩ := mem_map.mp hp
  change cubeMask m = p at hmp
  rw [← hx', ← hmp]
  obtain ⟨h03, h05, h811, h813⟩ := synchronize_prism_leaves hr hb hS u
  obtain ⟨h10, h13, h15⟩ := lower_leaf_masks
  obtain ⟨h98, h911, h913⟩ := upper_leaf_masks
  simp only [leafAxes, mem_insert, mem_singleton] at hi
  simp only [mem_insert, mem_singleton] at hm
  rcases hi with rfl | rfl | rfl
  · rfl
  · rcases hm with rfl | rfl
    · simpa only [flip_lift_transverse, h10, h13] using h03.symm
    · simpa only [flip_lift_transverse, h98, h911] using h811.symm
  · rcases hm with rfl | rfl
    · simpa only [flip_lift_transverse, h10, h15] using h05.symm
    · simpa only [flip_lift_transverse, h98, h913] using h813.symm

private theorem closed_eq_empty_of_no_flip {C T : Finset (Q 9)}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hsub : T ⊆ C)
    (hclosed : ∀ x ∈ T, ∀ i : Fin 9, flip x i ∈ C → flip x i ∈ T)
    (i : Fin 9) (hmiss : ∀ x ∈ T, flip x i ∉ T) : T = ∅ := by
  classical
  have hrT : ((hypercube 9).induce (T : Set (Q 9))).IsRegularOfDegree 3 := by
    intro x
    have hx : x.val ∈ T := x.property
    have hN : (hypercube 9).neighborFinset x.val ∩ T =
        (hypercube 9).neighborFinset x.val ∩ C := by
      ext y
      simp only [mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hxy, hy⟩
        exact ⟨hxy, hsub hy⟩
      · rintro ⟨hxy, hy⟩
        obtain ⟨j, rfl⟩ := adjacent_exists_flip hxy
        exact ⟨hxy, hclosed x.val hx j hy⟩
    calc
      _ = ((hypercube 9).neighborFinset x.val ∩ T).card := (selected_neighbor_card hx).symm
      _ = ((hypercube 9).neighborFinset x.val ∩ C).card := congrArg Finset.card hN
      _ = _ := selected_neighbor_card (hsub hx)
      _ = 3 := hr.degree_eq ⟨x.val, hsub hx⟩
  have hedge : directionEdges T i = 0 := by
    unfold directionEdges
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro x hx he
    exact hmiss x hx he.2
  have hcount := direction_edge_count (d := 3) T hrT (balanced_subset hb hsub) i
  exact card_eq_zero.mp (by simpa only [hedge, Nat.mul_zero] using hcount.symm)

/-- The three leaves exhaust the selected directions of every prism centre vertex. -/
theorem directions_of_prism_centre {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hS : chosenSupport C b = prism.map cubeMask.toEmbedding)
    {x : Q 9} (hx : x ∈ C)
    (hp : x ∘ transverse ∈ ({1, 9} : Finset Mask).map cubeMask.toEmbedding) :
    directions C x = {transverse 0, transverse 1, transverse 2} := by
  classical
  let T := C.filter fun x => x ∘ transverse ∈ centreMasks ∧ flip x (transverse 0) ∉ C
  have hsub : T ⊆ C := filter_subset _ _
  have hclosed : ∀ x ∈ T, ∀ i : Fin 9, flip x i ∈ C → flip x i ∈ T := by
    intro x hx i hy
    obtain ⟨hxC, hxcentre, hxmissing⟩ := mem_filter.mp hx
    have hi : i ∉ leafAxes := fun hi =>
      hxmissing ((centre_leaf_iff hr hb hS hxcentre hi).mp hy)
    let y := flip x i
    have hycentre : y ∘ transverse ∈ centreMasks := centre_flip_preserved hxcentre hi
    refine mem_filter.mpr ⟨hy, hycentre, ?_⟩
    intro hyleaf
    have hleaves : leafAxes ⊆ directions C y := by
      intro j hj
      exact (mem_directions C y j).mpr ((centre_leaf_iff hr hb hS hycentre hj).mpr hyleaf)
    have hfull : leafAxes = directions C y :=
      eq_of_subset_of_card_le hleaves (by rw [regular_directions C hr hy, leafAxes_card])
    apply hi
    rw [hfull, mem_directions]
    simpa only [y, BalancedCriticalSpectrum.flip_flip] using hxC
  have hT : T = ∅ := closed_eq_empty_of_no_flip hr hb hsub hclosed (transverse 0)
    (fun x hx hx' => (mem_filter.mp hx).2.2 (hsub hx'))
  have hleaf : flip x (transverse 0) ∈ C := by
    by_contra hn
    have hbad : x ∈ T := mem_filter.mpr ⟨hx, hp, hn⟩
    simpa only [hT, notMem_empty] using hbad
  have hdirs : leafAxes ⊆ directions C x := by
    intro j hj
    exact (mem_directions C x j).mpr ((centre_leaf_iff hr hb hS hp hj).mpr hleaf)
  exact (eq_of_subset_of_card_le hdirs (by rw [regular_directions C hr hx, leafAxes_card])).symm

#print axioms directions_of_prism_centre

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPrismSymmetry
