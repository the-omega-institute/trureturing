/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9MonochromaticExclusion
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The four normalized pure-pair layouts exhaust and exclude monochromatic purity. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticActualExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9PurePairAndTop
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9PureTripleAndTop

/-! Coordinate permutations reduce the seven pure fibres to mask profiles.
Odd-neighbour completion in the free cube excludes the profiles that survive. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions flip_injective)
open Q9MonochromaticProfiles (Mask normalizeAt mixedList profileTable pure)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9InactiveContactFibre (sameFibre)
open CubeStarParity (no_disjoint_pair_rows no_pair_and_top_shape no_triple_and_top_shape)
open HuangThreeColumnIntegrality (neighbors common_neighbors_card_le_two)
open CoordinateHalves.BinaryCubeKernelSupport (cubeFinsetEquiv cubeFinsetEquiv_flip)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private next rowDegree from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarRows
open private coordinateBank_card coordinateBank_degree opposite_mem_iff_odd
  coordinateBank_in_star_of_distance_four from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
open private normalized_flip row_filter_card_under_permutation from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticActualExclusion
open private five_axis_cross_distance from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre

open Classical in
private theorem stars_inter_card_le_two (c r : Q 5) (hcr : c ≠ r) :
    ((univ.image (flip c)) ∩ (univ.image (flip r))).card ≤ 2 := by
  let enc := cubeFinsetEquiv 5
  have hsub : ((univ.image (flip c)) ∩ (univ.image (flip r))).map enc.toEmbedding ⊆
      neighbors (enc c) ∩ neighbors (enc r) := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
    have hmem (s : Q 5) (hs : v ∈ univ.image (flip s)) : enc v ∈ neighbors (enc s) := by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨i, mem_univ _, (cubeFinsetEquiv_flip s i).symm⟩
    exact mem_inter.mpr ⟨hmem _ (mem_inter.mp hv).1, hmem _ (mem_inter.mp hv).2⟩
  simpa only [card_map] using (card_le_card hsub).trans
    (common_neighbors_card_le_two (enc.injective.ne hcr))

set_option maxHeartbeats 1000000 in
open Classical in
/-- A seven-pure layout with the same colour at every pure fibre is
impossible once the count classification and the 33-point opposite
parity budget have been imposed. -/
theorem no_monochromatic_classified_pure_set {C D : Finset (Q 9)} (b : Bool)
    (hr : ((D5.S3.Combinatorics.Graph.Hypercube.hypercube 9).induce
      (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbal : BalancedCriticalSpectrum.IsBalanced D)
    (hD : ∀ x ∈ D, (directions D x).card = 3)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hOpp : (D.filter (fun x => cubeParity x = !b)).card = 33)
    (z : Q 4) (σ : Equiv.Perm (Fin 4)) (P : Finset (Q 4)) (a t : Mask) :
    let chart := normalizeAt z σ
    let bank (S : Finset (Q 9)) (q : Q 4) :=
      (S.filter (fun x => cubeParity x = b)).filter (fun x => x ∘ g = q)
    P.map chart.toEmbedding = pure a t →
    (∀ q ∈ P, bank D q = ∅) →
    (∀ q ∉ P, (bank C q).Nonempty) →
    ((mixedList a t).map (fun m => (bank D (chart.symm m)).card) ∈ profileTable a t) →
    False := by
  intro chart bank hP hzero hpos hprofile
  let split := fibreCoordinates g e hcover
  let B (m : Mask) := coordinateBank D b split (chart.symm m)
  let R (m : Mask) := coordinateBank D (!b) split (chart.symm m)
  have hCard (m : Mask) : (B m).card = (bank D (chart.symm m)).card :=
    coordinateBank_card D b g e hcover _
  have hsum : (∑ m : Mask, (R m).card) = 33 := by
    let U := D.filter fun x => cubeParity x = !b
    have hrow (m : Mask) : (R m).card = (U.filter (fun x => chart (x ∘ g) = m)).card := by
      change (coordinateBank D (!b) split (chart.symm m)).card = _
      rw [coordinateBank_card]
      congr 1
      ext x
      simp [U, ← chart.apply_eq_iff_eq]
    simp_rw [hrow]
    rw [← show U.card = 33 from hOpp]
    simpa using sum_card_fiberwise_eq_card_filter U (univ : Finset Mask)
      (fun x => chart (x ∘ g))
  have hclass (m : Mask) : chart.symm m ∈ P ↔ m ∈ pure a t := by
    simpa only [← hP, mem_map_equiv]
  have hPure (m : Mask) (hm : m ∈ pure a t) : B m = ∅ :=
    card_eq_zero.mp (by rw [hCard, hzero _ ((hclass m).mpr hm), card_empty])
  have hTransport (s : Bool) (m : Mask) (u : Q 5) :
      (univ.filter (fun i : Fin 4 =>
        u ∈ coordinateBank D s split (flip (chart.symm m) i))).card =
        (univ.filter (fun i : Fin 4 =>
          u ∈ coordinateBank D s split (chart.symm (next m i)))).card := by
    have hi (i : Fin 4) : flip (chart.symm m) i = chart.symm (next m (σ i)) := by
      apply chart.injective
      rw [normalized_flip, chart.apply_symm_apply, chart.apply_symm_apply]
      rfl
    simp_rw [hi]
    exact row_filter_card_under_permutation
      (fun i => u ∈ coordinateBank D s split (chart.symm (next m i))) σ
  have hParity (m : Mask) (u : Q 5) : u ∈ R m ↔ Odd (rowDegree B m u) := by
    have h := opposite_mem_iff_odd D b hr hbal g e hcover (chart.symm m) u
    change u ∈ R m ↔ Odd ((directions (B m) u).card + _) at h
    rw [hTransport] at h
    exact h
  have hReg (m : Mask) (u : Q 5) (hu : u ∈ R m) : rowDegree B m u = 3 := by
    have h := coordinateBank_degree D b hD g e hcover (chart.symm m) u hu
    change (directions (B m) u).card + _ = 3 at h
    rw [hTransport] at h
    exact h
  have hChosen (m : Mask) (u : Q 5) (hu : u ∈ B m) : rowDegree R m u = 3 := by
    have hu' : u ∈ coordinateBank D (!(!b)) split (chart.symm m) := by
      simpa only [Bool.not_not] using hu
    have h := coordinateBank_degree D (!b) hD g e hcover (chart.symm m) u hu'
    change (directions (R m) u).card + _ = 3 at h
    rw [hTransport] at h
    exact h
  have hStar (m : Mask) (hm : m ∉ pure a t) :
      ∃ c : Q 5, B m ⊆ univ.image (flip c) := by
    obtain ⟨c, hc⟩ := hpos _ (fun h => hm ((hclass m).mp h))
    obtain ⟨hc', hcm⟩ := mem_filter.mp hc
    obtain ⟨hcC, hcb⟩ := mem_filter.mp hc'
    refine ⟨fun i => !c (e i), coordinateBank_in_star_of_distance_four D b g e hcover
      (chart.symm m) c hcm ?_⟩
    intro y hyD hyb hym
    have hsame : sameFibre (univ.map e) c y := by
      intro k hk
      obtain ⟨i, rfl⟩ := (hcover k).mp hk
      exact congrFun (hym.trans hcm.symm) i
    exact five_axis_cross_distance b c _ (by simp) hsep hinside hcC hyD hcb hyb
      (fun _ _ => rfl) hsame
  have hLeaves (m : Mask) (hm : m ∉ pure a t) :
      ∃ (c : Q 5) (I : Finset (Fin 5)), I.card = (B m).card ∧ B m = I.image (flip c) := by
    obtain ⟨c, hc⟩ := hStar m hm
    let I := univ.filter (fun i : Fin 5 => flip c i ∈ B m)
    have he : B m = I.image (flip c) := by
      ext u
      constructor
      · intro hu
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hc hu)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hu⟩)
      · rintro hu
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
        exact (mem_filter.mp hi).2
    exact ⟨c, I, by rw [he, card_image_of_injective _ (flip_injective c)], he⟩
  have hFull (m : Mask) (hm : m ∉ pure a t) (h : (B m).card = 5) :
      ∃ c : Q 5, B m = univ.image (flip c) := by
    obtain ⟨c, hc⟩ := hStar m hm
    exact ⟨c, eq_of_subset_of_card_le hc (by rw
      [card_image_of_injective _ (flip_injective c), card_univ, Fintype.card_fin, h])⟩
  have hcounts : (mixedList a t).map (fun m => (B m).card) ∈ profileTable a t := by
    simpa only [hCard] using hprofile
  by_cases h12 : (a,t) = (3,12)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
    rw [show pure 3 12 = ({0,1,2,3,4,8,12} : Finset Mask) by decide] at hPure
    let d (m : Mask) := (B m).card
    have hh : [d 5,d 6,d 7,d 9,d 10,d 11,d 13,d 14,d 15] ∈ profileTable 3 12 := by
      simpa only [show mixedList 3 12 = [5,6,7,9,10,11,13,14,15] from by decide,
        List.map_cons, List.map_nil] using hcounts
    have hcase : d 15 = 5 ∨ d 15 = 3 ∧ d 7 = 5 ∨ d 15 = 3 ∧ d 13 = 5 := by
      simp [profileTable] at hh
      rcases hh with h | h | h | h | h
      all_goals
        obtain ⟨_,_,h7,_,_,_,h13,_,h15⟩ := h
        omega
    obtain ⟨c, I, hI, hTop⟩ := hLeaves 15 (by decide)
    refine no_disjoint_pair_rows B R hPure hParity hReg hChosen c I hTop ?_
    rw [hI]
    rcases hcase with h | ⟨h, h7⟩ | ⟨h, h13⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, hFull 7 (by decide) h7⟩)
    · exact Or.inr (Or.inr ⟨h, hFull 13 (by decide) h13⟩)
  by_cases h13 : (a,t) = (3,13)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h13
    exact no_last_shape_of_classified_pure_set b hr hbal hD g e hcover hsep hinside z σ P
      hP hzero hpos hprofile
  by_cases h15 : (a,t) = (3,15)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h15
    rw [show pure 3 15 = ({0,1,2,3,4,8,15} : Finset Mask) by decide] at hPure
    have hh := hcounts
    simp [profileTable, show mixedList 3 15 = [5,6,7,9,10,11,12,13,14] from by decide] at hh
    obtain ⟨h5,h6,h7,_,_,_,h12,h13,h14⟩ := hh
    obtain ⟨c, I, hI, hE⟩ := hLeaves 12 (by decide)
    obtain ⟨d, J, hJ, hG⟩ := hLeaves 7 (by decide)
    obtain ⟨r, hF⟩ := hFull 13 (by decide) h13
    obtain ⟨s, hH⟩ := hFull 14 (by decide) h14
    exact no_pair_and_top_shape B R hPure hParity hReg hChosen
      h5 h6 c I (hI.trans h12) hE d J (hJ.trans h7) hG r s hF hH
      (fun hrs => by rw [hF, hH]; exact stars_inter_card_le_two r s hrs) hsum
  by_cases h715 : (a,t) = (7,15)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h715
    rw [show pure 7 15 = ({0,1,2,4,7,8,15} : Finset Mask) by decide] at hPure
    have hh := hcounts
    simp [profileTable, show mixedList 7 15 = [3,5,6,9,10,11,12,13,14] from by decide] at hh
    obtain ⟨h3,h5,h6,h9,h10,h11,h12,h13,h14⟩ := hh
    refine no_triple_and_top_shape B R hPure hParity hReg ?_ ?_
      stars_inter_card_le_two hsum
    · intro m hm
      have hsize : (B m).card = 3 := by
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hnot : m ∉ pure 7 15 := by
        exact (show ∀ m ∈ ({3,5,6,9,10,12} : Finset Mask), m ∉ pure 7 15 by decide) m hm
      simpa only [hsize] using hLeaves m hnot
    · intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hFull 11 (by decide) h11
      · exact hFull 13 (by decide) h13
      · exact hFull 14 (by decide) h14
  simpa [profileTable, h12, h13, h15, h715] using hcounts

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
