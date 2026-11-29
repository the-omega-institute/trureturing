/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SaturatedEdgeBridge
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The saturated opposite banks are bounded by the residual three-cube cut. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SaturatedEdgeGeometry
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SaturatedEdgeQuotient
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
import Mathlib.Data.Fintype.EquivFin

/-! The inactive pairs above the residual three-cube account for both opposite banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SaturatedEdgeBridge

open Finset
local notation "cubeFlip" => BalancedCriticalSpectrum.flip
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q IsBalanced)
open BalancedCubeGirth (flip_comm)
open BalancedCubeComponentBoundary (directions)
open Q9FibreTransverseDegree (parityBank)
open Q9InactiveContactFibre (sameFibre)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9SaturatedEdgeGeometry
open Q9SaturatedEdgeQuotient
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private sameFibre_flip_both from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence
open private two_flip_involutive from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PurePairInvariance
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private projected_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates

open Classical in
/-- The two opposite-parity banks of the union have total occupancy at most ten
when the nonempty chosen banks saturate the adjacent-fibre packing bound. -/
theorem saturated_opposite_banks_le_ten {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9} (hi : i ∉ univ.map e)
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hL : (parityBank C (univ.map e) z b).Nonempty)
    (hR : (parityBank D (univ.map e) (cubeFlip z i) b).Nonempty)
    (hsat : (parityBank C (univ.map e) z b).card +
      (parityBank D (univ.map e) (cubeFlip z i) b).card = 16)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ (hypercube 9).Adj u v)
    (hdeg : ∀ u ∈ C ∪ D, (directions (C ∪ D) u).card ≤ 3)
    (hbal : IsBalanced (C ∪ D)) :
    (parityBank (C ∪ D) (univ.map e) z (!b)).card +
      (parityBank (C ∪ D) (univ.map e) (cubeFlip z i) (!b)).card ≤ 10 := by
  let A := univ.map e
  let E := A \ ({j, k} : Finset (Fin 9))
  have hpair_sub : ({j, k} : Finset (Fin 9)) ⊆ A := by
    intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact hj
    · obtain rfl := mem_singleton.mp hl
      exact hk
  have hE : E.card = 3 := by
    dsimp only [E]
    rw [card_sdiff_of_subset hpair_sub, card_pair hjk] <;> simp [A]
  let equiv : Fin 3 ≃ ↥E := (Finset.equivFinOfCardEq hE).symm
  let f : Fin 3 ↪ Fin 9 := equiv.toEmbedding.trans (Function.Embedding.subtype (· ∈ E))
  have hf : univ.map f = E := by
    ext l
    rw [mem_map]
    constructor
    · rintro ⟨t, _, rfl⟩
      exact (equiv t).property
    · intro hl
      refine ⟨equiv.symm ⟨l, hl⟩, mem_univ _, ?_⟩
      change (equiv (equiv.symm ⟨l, hl⟩)).val = l
      rw [Equiv.apply_symm_apply]
  have hfE (t : Fin 3) : f t ∈ E := (equiv t).property
  have hfi (t : Fin 3) : f t ≠ i := by
    intro h
    have ht := (mem_sdiff.mp (hfE t)).1
    rw [h] at ht
    exact hi ht
  have hfj (t : Fin 3) : f t ≠ j := fun h => (mem_sdiff.mp (hfE t)).2 (by simp [h])
  let project (y : Q 9) : Q 3 := y ∘ f
  have hproject_off (y : Q 9) {l : Fin 9} (hl : ∀ t, f t ≠ l) :
      project (cubeFlip y l) = project y := by
    funext t
    change cubeFlip y l (f t) = y (f t)
    rw [BalancedCriticalSpectrum.flip, Function.update_of_ne (hl t)]
  have hkeep {c y : Q 9} (hy : sameFibre A c y) {l : Fin 9} (hl : l ∈ A) :
      sameFibre A c (cubeFlip y l) :=
    fun t ht => (flip_same_fibre (z := y) hl t ht).trans (hy t ht)
  choose x hx hpar hproject hpair using
    fun r : Q 3 => residual_slice z (!b) hjk hj hk f hf r
  let opp (y : Q 9) : Q 9 := cubeFlip (cubeFlip y j) k
  let P (y : Q 9) : Finset (Q 9) := {y, opp y}
  have hclassL (r : Q 3) (y : Q 9) :
      (sameFibre A z y ∧ parity y = !b ∧ project y = r) ↔ y ∈ P (x r) := by
    simpa only [P, opp, mem_insert, mem_singleton] using hpair r y

  -- The cross-edge double cubeFlip takes a left opposite pair to its right pair.
  let cross : Q 9 ↪ Q 9 := ⟨fun y => cubeFlip (cubeFlip y j) i, (two_flip_involutive j i).injective⟩
  have hcross (y : Q 9) : cross (cross y) = y := two_flip_involutive j i y
  have hcross_comm (y : Q 9) : cross (opp y) = opp (cross y) := by
    change cubeFlip (cubeFlip (cubeFlip (cubeFlip y j) k) j) i =
      cubeFlip (cubeFlip (cubeFlip (cubeFlip y j) i) j) k
    rw [flip_comm (cubeFlip y j) k j, flip_comm (cubeFlip y j) i j]
    simpa only [BalancedCriticalSpectrum.flip_flip] using flip_comm y k i
  have hcross_j (y : Q 9) : cubeFlip (cross y) j = cubeFlip y i := by
    change cubeFlip (cubeFlip (cubeFlip y j) i) j = cubeFlip y i
    rw [flip_comm y j i, BalancedCriticalSpectrum.flip_flip]
  have hcrossF {c y : Q 9} (hy : sameFibre A c y) :
      sameFibre A (cubeFlip c i) (cross y) :=
    sameFibre_flip_both (hkeep hy hj) i
  have hcrossParity (y : Q 9) : parity (cross y) = parity y := by
    change parity (cubeFlip (cubeFlip y j) i) = parity y
    rw [parity_flip, parity_flip, Bool.not_not]
  have hcrossProject (y : Q 9) : project (cross y) = project y :=
    (hproject_off (cubeFlip y j) hfi).trans (hproject_off y hfj)
  have hmap_pair (y : Q 9) : (P y).map cross = P (cross y) := by
    simp only [P, map_insert, map_singleton, hcross_comm]
  have hclassR (r : Q 3) (y : Q 9) :
      (sameFibre A (cubeFlip z i) y ∧ parity y = !b ∧ project y = r) ↔
        y ∈ P (cross (x r)) := by
    rw [← hmap_pair, mem_map]
    constructor
    · rintro ⟨hy, hypar, hyproj⟩
      refine ⟨cross y, (hclassL r (cross y)).mp ⟨?_, ?_, ?_⟩, hcross y⟩
      · simpa only [BalancedCriticalSpectrum.flip_flip] using hcrossF hy
      · exact (hcrossParity y).trans hypar
      · exact (hcrossProject y).trans hyproj
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hvF, hvpar, hvproj⟩ := (hclassL r v).mpr hv
      exact ⟨hcrossF hvF, (hcrossParity v).trans hvpar, (hcrossProject v).trans hvproj⟩

  -- The chosen partition makes ownership independent of the opposite corner used.
  let owner (r : Q 3) : Bool := decide (cubeFlip (x r) j ∈ C)
  have hpartition := saturated_chosen_partition b z e hi hj hk hmj hmk hsat
  have hdisj : Disjoint ((parityBank C A z b).image (fun y => cubeFlip (cubeFlip y i) j))
      (parityBank D A (cubeFlip z i) b) := hpartition.1
  have hcorners {y : Q 9} (hy : sameFibre A z y) (hypar : parity y = !b) :
      (cubeFlip y j ∈ C → cubeFlip y k ∈ C) ∧ (cubeFlip y i ∈ D ↔ cubeFlip y j ∉ C) := by
    have hexcl (hyD : cubeFlip y i ∈ D) (hyC : cubeFlip y j ∈ C) : False := by
      have hjL : cubeFlip y j ∈ parityBank C A z b :=
        mem_parityBank.mpr ⟨hyC, hkeep hy hj, by rw [parity_flip, hypar, Bool.not_not]⟩
      have hiR : cubeFlip y i ∈ parityBank D A (cubeFlip z i) b :=
        mem_parityBank.mpr ⟨hyD, sameFibre_flip_both hy i,
          by rw [parity_flip, hypar, Bool.not_not]⟩
      exact disjoint_left.mp hdisj (mem_image.mpr ⟨cubeFlip y j, hjL, hcross_j y⟩) hiR
    rcases saturated_slice_ownership b z e hi hj hk hmj hmk hsat hy hypar with h | h
    · exact ⟨fun _ => h.2, ⟨hexcl, fun hn => (hn h.1).elim⟩⟩
    · exact ⟨fun hyC => (h.1 hyC).elim, ⟨hexcl, fun _ => h.2.1⟩⟩
  have hownerTrue (r : Q 3) (y : Q 9)
      (hy : sameFibre A z y ∧ parity y = !b ∧ project y = r) :
      owner r = true ↔ cubeFlip y j ∈ C := by
    have hmem := (hclassL r y).mp hy
    simp only [P, mem_insert, mem_singleton] at hmem
    simp only [owner, decide_eq_true_eq]
    rcases hmem with rfl | rfl
    · rfl
    · constructor
      · intro hC
        change cubeFlip (cubeFlip (cubeFlip (x r) j) k) j ∈ C
        rw [flip_comm (cubeFlip (x r) j) k j, BalancedCriticalSpectrum.flip_flip]
        exact (hcorners (hx r) (hpar r)).1 hC
      · intro hC
        simpa only [opp, BalancedCriticalSpectrum.flip_flip] using (hcorners hy.1 hy.2.1).1 hC
  have hownerFalse (r : Q 3) (y : Q 9)
      (hy : sameFibre A z y ∧ parity y = !b ∧ project y = r) :
      owner r = false ↔ cubeFlip y i ∈ D := by
    rw [Bool.eq_false_iff]
    exact (not_congr (hownerTrue r y hy)).trans (hcorners hy.1 hy.2.1).2.symm
  have htrue : ∃ r, owner r = true := by
    obtain ⟨u, hu⟩ := hL
    obtain ⟨huC, huF, hupar⟩ := mem_parityBank.mp hu
    refine ⟨project u, (hownerTrue _ (cubeFlip u j)
      ⟨hkeep huF hj, by rw [parity_flip, hupar], hproject_off u hfj⟩).mpr ?_⟩
    simpa only [BalancedCriticalSpectrum.flip_flip] using huC
  have hfalse : ∃ r, owner r = false := by
    obtain ⟨v, hv⟩ := hR
    obtain ⟨hvD, hvF, hvpar⟩ := mem_parityBank.mp hv
    have hvF' : sameFibre A z (cubeFlip v i) := by
      simpa only [BalancedCriticalSpectrum.flip_flip] using sameFibre_flip_both hvF i
    refine ⟨project v, (hownerFalse _ (cubeFlip v i)
      ⟨hvF', by rw [parity_flip, hvpar], hproject_off v hfi⟩).mpr ?_⟩
    simpa only [BalancedCriticalSpectrum.flip_flip] using hvD
  have hneighbour (r : Q 3) (t : Fin 3) :
      (owner (cubeFlip r t) = true ↔ cubeFlip (x r) (f t) ∈ C) ∧
      (owner (cubeFlip r t) = false ↔ cubeFlip (cross (x r)) (f t) ∈ D) := by
    let w := cubeFlip (cubeFlip (x r) (f t)) j
    have hw : sameFibre A z w ∧ parity w = !b ∧ project w = cubeFlip r t := by
      refine ⟨hkeep (hkeep (hx r) (mem_sdiff.mp (hfE t)).1) hj, ?_, ?_⟩
      · simp only [w, parity_flip, Bool.not_not, hpar]
      · exact (hproject_off (cubeFlip (x r) (f t)) hfj).trans
          ((projected_flip f (x r) t).trans (congrArg (fun s => cubeFlip s t) (hproject r)))
    have hwRight : cubeFlip w i = cubeFlip (cross (x r)) (f t) := by
      change cubeFlip (cubeFlip (cubeFlip (x r) (f t)) j) i = cubeFlip (cubeFlip (cubeFlip (x r) j) i) (f t)
      rw [flip_comm (x r) (f t) j, flip_comm (cubeFlip (x r) j) (f t) i]
    exact ⟨by simpa only [w, BalancedCriticalSpectrum.flip_flip] using hownerTrue _ w hw,
      by simpa only [hwRight] using hownerFalse _ w hw⟩
  have hdegree (r : Q 3) (a : Bool) (ha : owner r = a) (M : Finset (Q 9)) (y : Q 9)
      (hh : ∀ t : Fin 3, owner (cubeFlip r t) = a ↔ cubeFlip y (f t) ∈ M) :
      sameColourDegree owner r = (E.filter fun l => cubeFlip y l ∈ M).card := by
    unfold sameColourDegree
    rw [← hf, filter_map, card_map]
    apply congrArg Finset.card
    apply filter_congr
    intro t _
    change (owner (cubeFlip r t) = owner r) ↔ cubeFlip y (f t) ∈ M
    rw [ha]
    exact hh t

  -- Count the occupied corners in the full opposite banks a slice at a time.
  let S := C ∪ D
  let U := parityBank S A z (!b)
  let V := parityBank S A (cubeFlip z i) (!b)
  let opposite (r : Q 3) :=
    (U.filter fun y => project y = r).card + (V.filter fun y => project y = r).card
  have hbank {c y : Q 9} {r : Q 3}
      (hclass : ∀ v, (sameFibre A c v ∧ parity v = !b ∧ project v = r) ↔ v ∈ P y) :
      ((parityBank S A c (!b)).filter fun v => project v = r) =
        (P y).filter (fun v => v ∈ S) := by
    ext v
    simp only [mem_filter, mem_parityBank]
    constructor
    · rintro ⟨⟨hvS, hvF, hvpar⟩, hvproj⟩
      exact ⟨(hclass v).mp ⟨hvF, hvpar, hvproj⟩, hvS⟩
    · rintro ⟨hv, hvS⟩
      obtain ⟨hvF, hvpar, hvproj⟩ := (hclass v).mpr hv
      exact ⟨⟨hvS, hvF, hvpar⟩, hvproj⟩
  have hcount (r : Q 3) :
      opposite r = ((P (x r)).filter fun y => y ∈ S).card +
        ((P (cross (x r))).filter fun y => y ∈ S).card := by
    dsimp only [opposite, U, V]
    rw [hbank (hclassL r), hbank (hclassR r)]
  have hcard_cross (y : Q 9) :
      ((P (cross y)).filter fun v => v ∈ S).card =
        ((P y).filter fun v => cross v ∈ S).card := by
    rw [← hmap_pair, filter_map, card_map]
    rfl
  have hmj' : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
    rwa [minimumDisplacements_swap_two D C b]
  have hmk' : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
    rwa [minimumDisplacements_swap_two D C b]
  have hsat' : (parityBank D A (cubeFlip z i) b).card +
      (parityBank C A (cubeFlip (cubeFlip z i) i) b).card = 16 := by
    rw [BalancedCriticalSpectrum.flip_flip, Nat.add_comm]
    exact hsat
  have hsep' : ∀ u ∈ D, ∀ v ∈ C, ¬ (hypercube 9).Adj u v :=
    fun u hu v hv hadj => hsep v hv u hu hadj.symm
  have hdeg' : ∀ u ∈ D ∪ C, (directions (D ∪ C) u).card ≤ 3 := by
    simpa only [union_comm D C] using hdeg
  have hbal' : IsBalanced (D ∪ C) := by
    simpa only [union_comm D C] using hbal
  have hslice (r : Q 3) : opposite r ≤ sliceCapacity (sameColourDegree owner r) := by
    rw [hcount r]
    have hxSpec : sameFibre A z (x r) ∧ parity (x r) = !b ∧ project (x r) = r :=
      ⟨hx r, hpar r, hproject r⟩
    cases hr : owner r with
    | true =>
      have hcap := saturated_owned_slice_capacity b z e hi hj hk hjk hmj hmk hsat
        hsep hdeg hbal (hx r) (hpar r) ((hownerTrue r (x r) hxSpec).mp hr)
      rw [hcard_cross, hdegree r true hr C (x r) (fun t => (hneighbour r t).1)]
      exact hcap
    | false =>
      have hjD : cubeFlip (cross (x r)) j ∈ D := by
        rw [hcross_j]
        exact (hownerFalse r (x r) hxSpec).mp hr
      have hcap := saturated_owned_slice_capacity b (cubeFlip z i) e hi hj hk hjk hmj' hmk' hsat'
        hsep' hdeg' hbal' (hcrossF (hx r)) ((hcrossParity _).trans (hpar r)) hjD
      change ((P (cross (x r))).filter fun y => y ∈ D ∪ C).card +
          ((P (cross (x r))).filter fun y => cross y ∈ D ∪ C).card ≤
        sliceCapacity ((E.filter fun l => cubeFlip (cross (x r)) l ∈ D).card) at hcap
      rw [union_comm D C] at hcap
      change ((P (cross (x r))).filter fun y => y ∈ S).card +
          ((P (cross (x r))).filter fun y => cross y ∈ S).card ≤ _ at hcap
      rw [← hcard_cross, hcross] at hcap
      rw [hdegree r false hr D (cross (x r)) (fun t => (hneighbour r t).2), Nat.add_comm]
      exact hcap
  have hsumU : U.card = ∑ r : Q 3, (U.filter fun y => project y = r).card :=
    card_eq_sum_card_fiberwise (f := project) (t := univ) (fun _ _ => mem_univ _)
  have hsumV : V.card = ∑ r : Q 3, (V.filter fun y => project y = r).card :=
    card_eq_sum_card_fiberwise (f := project) (t := univ) (fun _ _ => mem_univ _)
  change U.card + V.card ≤ 10
  rw [hsumU, hsumV, ← sum_add_distrib]
  exact sum_opposite_le_ten hfalse htrue opposite hslice

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SaturatedEdgeBridge
