/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyOfGeometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9ChosenOutsideMixed
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyCover
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9GeometricNumericalBridge

/-! Exclude a single empty chosen-parity bank in the eight-pure geometric branch. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyOfGeometry

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions directions_card)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9GeometricNumericalBridge (pureWords pureMasks)
open Q9TransverseEdgeProfile (bank mem_bank)
open SupportedEigenSaturation (selected_neighbor_card)
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram

open Q9EightPureOppositeEdges (chosen_outside_mixed_ge_three)
open private component mem_pureMasks pure_union_iff from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9GeometricNumericalData
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter

open Classical in
/-- The five-free-axis, eight-pure branch has no configuration with exactly one
empty bank in the selected parity. -/
theorem no_one_empty {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsize : C.card + D.card = 258) (hP : (pureWords C D b g).card = 8)
    (hE : ((univ : Finset (Q 4)).filter fun p => bank (C ∪ D) g b p = ∅).card = 1) :
    False := by
  let U := C ∪ D
  let P := pureMasks C D b g
  let W := P false ∪ P true
  let E := ((univ : Finset (Q 4)).filter (fun p => bank U g b p = ∅)).map
    cubeMask.symm.toEmbedding
  have hCD : Disjoint C D := disjoint_left.mpr fun x hx hy => by
    have h := hsep x hx x hy
    simp at h
  have hno (x : Q 9) (hx : x ∈ C) (y : Q 9) (hy : y ∈ D) :
      ¬ (hypercube 9).Adj x y := by
    change hammingDist x y ≠ 1
    have := hsep x hx y hy
    omega
  have hbal : IsBalanced U := balanced_union hCD hno hc hd
  have hdeg (x : Q 9) (hx : x ∈ U) : (directions U x).card = 3 := by
    rcases mem_union.mp hx with hxc | hxd
    · have h : directions U x = directions C x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_left fun hy => hno x hxc _ hy (BalancedCriticalSpectrum.flip_adj x i)
      rw [h, regular_directions C hrC hxc]
    · have h : directions U x = directions D x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_right fun hy => hno _ hy x hxd (BalancedCriticalSpectrum.flip_adj x i).symm
      rw [h, regular_directions D hrD hxd]
  have hreg : ((hypercube 9).induce (U : Set (Q 9))).IsRegularOfDegree 3 := by
    intro x
    have h := hdeg x.val x.property
    rw [directions_card] at h
    have he : U.filter (fun y => (hypercube 9).Adj x.val y) =
        (hypercube 9).neighborFinset x.val ∩ U := by
      ext y
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [he, selected_neighbor_card x.property] at h
    exact h
  have hsizeU : U.card = 258 := by rw [show U = C ∪ D from rfl, card_union_of_disjoint hCD, hsize]
  have hPmem (p : Mask) : p ∈ W ↔
      ((bank C g b (cubeMask p)).Nonempty ∧ bank D g b (cubeMask p) = ∅) ∨
      (bank C g b (cubeMask p) = ∅ ∧ (bank D g b (cubeMask p)).Nonempty) := by
    rw [show p ∈ W ↔ cubeMask p ∈ pureWords C D b g from pure_union_iff p]
    simp [pureWords]
  have hEmem (p : Mask) : p ∈ E ↔ bank U g b (cubeMask p) = ∅ := by
    simp only [E, mem_map_equiv, Equiv.symm_symm, mem_filter, mem_univ, true_and]
  have hbank (p : Mask) : bank U g b (cubeMask p) =
      bank C g b (cubeMask p) ∪ bank D g b (cubeMask p) := by
    ext x
    simp only [U, mem_bank, mem_union]
    tauto
  have hdis : Disjoint W E := disjoint_left.mpr fun p hp he => by
    rw [hEmem, hbank, union_eq_empty] at he
    rw [hPmem, nonempty_iff_ne_empty, nonempty_iff_ne_empty] at hp
    tauto
  have hm (p : Mask) (hp : p ∈ Q9EmptyBankFlow.mixed W E) :
      (bank C g b (cubeMask p)).Nonempty ∧ (bank D g b (cubeMask p)).Nonempty := by
    simp only [Q9EmptyBankFlow.mixed, mem_sdiff, mem_univ, true_and, mem_union,
      hPmem, hEmem, hbank, union_eq_empty, nonempty_iff_ne_empty] at hp ⊢
    tauto
  have hPE : Disjoint (P false) (P true) := disjoint_left.mpr fun p hp hq =>
    (mem_pureMasks.mp hp).1.ne_empty (mem_pureMasks.mp hq).2
  have hW : W.card = 8 := by
    have hmap : W.map cubeMask.toEmbedding = pureWords C D b g := by
      ext p
      obtain ⟨q,rfl⟩ := cubeMask.surjective p
      rw [mem_map_equiv, cubeMask.symm_apply_apply]
      exact pure_union_iff q
    rw [← card_map cubeMask.toEmbedding, hmap, hP]
  have hEc : E.card = 1 := by simpa only [E, U, card_map] using hE
  let M := Q9EmptyBankFlow.mixed W E
  have hMc : M.card = 7 := by
    rw [show M = univ \ (W ∪ E) from rfl, card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint hdis, hW, hEc, card_univ]
    decide
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨x,hx⟩ := (hm p hp).1
  obtain ⟨y,hy⟩ := (hm p hp).2
  have hCn : C.Nonempty := ⟨x,(mem_bank.mp hx).1⟩
  have hDn : D.Nonempty := ⟨y,(mem_bank.mp hy).1⟩
  let S := (W ∪ E).map cubeMask.toEmbedding
  have hSm (p : Q 4) (hp : p ∉ S) :
      (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty := by
    obtain ⟨q,rfl⟩ := cubeMask.surjective p
    apply hm
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hq
    exact hp (mem_map.mpr ⟨q,hq,rfl⟩)
  have hSb (c : Bool) (hzero : P c = ∅) (p : Q 4) (hp : p ∈ S) :
      bank (component C D c) g b p = ∅ := by
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    rcases mem_union.mp hq with hq | hq
    · have h' : q ∈ P (!c) := by
        cases c
        · rcases mem_union.mp hq with hq | hq
          · simp [hzero] at hq
          · exact hq
        · rcases mem_union.mp hq with hq | hq
          · exact hq
          · simp [hzero] at hq
      have hz := (mem_pureMasks.mp h').2
      rw [Bool.not_not] at hz
      exact hz
    · have hz := (hEmem q).mp hq
      rw [hbank, union_eq_empty] at hz
      cases c
      · exact hz.1
      · exact hz.2
  have hBoth (c : Bool) : (P c).Nonempty := by
    by_contra hz
    have hz' : P c = ∅ := not_nonempty_iff_eq_empty.mp hz
    have hzero := sum_eq_zero (s := S) (f := fun p => (bank (component C D c) g b p).card)
      (fun p hp => by rw [hSb c hz' p hp, card_empty])
    cases c
    · have hthree := chosen_outside_mixed_ge_three b g e hcover hsep hinside hc hd
        hrC hrD hCn S hSm hsize
      change (∑ p ∈ S,(bank C g b p).card) = 0 at hzero
      omega
    · have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) :
          2 ≤ hammingDist x y := hammingDist_comm y x ▸ hsep y hy x hx
      have hinside' : ∀ T ∈ minimumDisplacements D C b 2, ¬ T ⊆ univ.map e := by
        rw [minimumDisplacements_swap_two D C b]
        exact hinside
      have hthree := chosen_outside_mixed_ge_three b g e hcover hsep' hinside' hd hc
        hrD hrC hDn S (fun p hp => (hSm p hp).symm) (by omega)
      change (∑ p ∈ S,(bank D g b p).card) = 0 at hzero
      omega
  have h := Q9OneEmptyColourProfile.of_geometry b e g hcover hsep hinside hc hd hrC hrD
    hCn hDn hbal hreg hsizeU hj hk hjk hmissing E (fun p hp => (hEmem p).mp hp) hm
  exact Q9OneEmptyCover.no_one_empty h hW hEc hPE hdis (hBoth false) (hBoth true)

#print axioms no_one_empty

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyOfGeometry
