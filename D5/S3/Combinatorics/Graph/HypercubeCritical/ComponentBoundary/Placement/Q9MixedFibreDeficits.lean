/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9MixedFibreDeficits
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: The occupied parity and directional edge totals constrain the mixed-fibre deficits. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9StarDeficitArithmetic

/-! Mixed and pure fibre deficits in the 258-point triangle-complement geometry. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9MixedFibreDeficits

open Finset
open Q9PureFibreEdgeCapacity
open scoped symmDiff
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q directionEndpoints directionEdges direction_edge_count)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective regular_directions)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (freeEdges restrictToFibre sameFibre)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9WeightedCutEnergy (directedPairCount cut_direction_energy)
open HuangThreeColumnIntegrality (neighbors mem_neighbors common_neighbors_card_le_two
  triple_common_neighbor)
open CoordinateHalves.BinaryCubeKernelSupport (cubeFinsetEquiv cubeFinsetEquiv_flip)
open private freeEdges_le_degree_sum flip_same_fibre closedPattern from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private endpoint_card_twice from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum
open private regular_parity_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9BoundaryGram
open private paritySide from D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeLowerBound
open private directedPairCount_symm from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedCutEnergy

open private freeEdges_eq_sum_directionEdges mixed_fibre_deficit_with_large_bank_exposure
  at_most_one_pure_interior from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

set_option maxHeartbeats 2200000 in
-- The proof elaborates both vertex and edge projections over the four-cube.
open Classical in
open scoped BigOperators in
/-- In the triangle-complement contact geometry with 258 vertices, the
five- and six-pure cases have explicit mixed occupancy and edge budgets.
With six pure fibres, every pure fibre has a mixed neighbour. -/
theorem triangle_complement_mixed_fibre_deficits {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : C.card + D.card = 258) :
    let bank (S : Finset (Q 9)) (p : Q 4) :=
      (S.filter (fun x => parity x = b)).filter (fun x => (fun i => x (g i)) = p)
    let M := univ.filter (fun p => (bank C p).Nonempty ∧ (bank D p).Nonempty)
    let P := univ.filter (fun p => ((bank C p).Nonempty ∧ bank D p = ∅) ∨
      (bank C p = ∅ ∧ (bank D p).Nonempty))
    let largeExposure := P.filter (fun p => ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M ∧
      (((bank C p).Nonempty ∧ (bank D (BalancedCriticalSpectrum.flip p i)).card = 5) ∨
        ((bank D p).Nonempty ∧ (bank C (BalancedCriticalSpectrum.flip p i)).card = 5)))
    let A := univ.map e
    let occ (p : Q 4) := (bank C p).card + (bank D p).card
    let edges (p : Q 4) := (freeEdges C (bank C p) A).card + (freeEdges D (bank D p) A).card
    let deficit := 6 * M.card - ∑ p ∈ M, occ p
    let loss := 15 * M.card - ∑ p ∈ M, edges p
    (P.card = 5 → M.card = 11 ∧ 5 * deficit + loss ≤ 12 ∧
      (∀ p ∈ M, 5 ≤ occ p) ∧ largeExposure = ∅) ∧
      (P.card = 6 → M.card = 10 ∧ 5 * deficit + loss + 21 * largeExposure.card ≤ 34 ∧
        3 * (deficit - (M.filter (fun p => occ p < 6)).card) ≤ loss ∧
        (∀ p ∈ P, ¬ ∀ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ P)) := by
  intro bank M P largeExposure A occ edges deficit loss
  let project (x : Q 9) : Q 4 := fun i => x (g i)
  let lift (p : Q 4) (l : Fin 9) : Bool :=
    if h : ∃ i, g i = l then p (Classical.choose h) else false
  let holes (p : Q 4) := 16 - occ p
  let F (h : ℕ) := if h = 2 then 3 else if h = 5 then 16 else min (5 * h - 6) (3 * (16 - h))
  have hA : A.card = 5 := by simp [A]
  have hc3 (x : Q 9) (hx : x ∈ C) : (directions C x).card ≤ 3 :=
    (regular_directions C hrC hx).le
  have hd3 (x : Q 9) (hx : x ∈ D) : (directions D x).card ≤ 3 :=
    (regular_directions D hrD hx).le
  have hparCard (S : Finset (Q 9)) :
      (paritySide S b).card = (S.filter (fun x => parity x = b)).card := by
    refine card_bij (s := paritySide S b) (t := S.filter (fun x => parity x = b))
      (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      have he : parity x.val = b := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨x.property, he⟩
    · intro x _ y _ he
      exact Subtype.ext he
    · intro x hx
      obtain ⟨hxS, hxB⟩ := mem_filter.mp hx
      let y : (S : Set (Q 9)) := ⟨x, hxS⟩
      have hy : y ∈ paritySide S b := mem_filter.mpr ⟨mem_univ y, hxB⟩
      exact ⟨y, hy, rfl⟩
  have htotal : 129 ≤ (C.filter (fun x => parity x = b)).card +
      (D.filter (fun x => parity x = b)).card := by
    have ha := regular_parity_card C b (by decide) hrC
    have hb := regular_parity_card D b (by decide) hrD
    rw [hparCard] at ha hb
    omega
  have h43 (i : Fin 9) : directionEdges C i + directionEdges D i = 43 := by
    have hC := direction_edge_count (d := 3) C hrC hc i
    have hD := direction_edge_count (d := 3) D hrD hd i
    omega
  have hedges : 215 ≤ (freeEdges C (C.filter (fun x => parity x = b)) A).card +
      (freeEdges D (D.filter (fun x => parity x = b)) A).card := by
    rw [freeEdges_eq_sum_directionEdges, freeEdges_eq_sum_directionEdges, ← sum_add_distrib]
    simp [h43, hA]
  have hout (i : Fin 4) : g i ∉ A := (hcover _).mpr ⟨i, rfl⟩
  have hcoord (p : Q 4) (i : Fin 4) : lift p (g i) = p i := by
    have hi : ∃ j, g j = g i := ⟨i, rfl⟩
    change (if h : ∃ j, g j = g i then p (Classical.choose h) else false) = p i
    rw [dite_eq_left hi, g.injective (Classical.choose_spec hi)]
  have hproj (p : Q 4) : project (lift p) = p := funext (hcoord p)
  have hbank (S : Finset (Q 9)) (x : Q 9) :
      bank S (project x) = (restrictToFibre S A x).filter (fun y => parity y = b) := by
    ext y
    have h : project y = project x ↔ sameFibre A x y := by
      constructor
      · intro he l hl
        obtain ⟨i, rfl⟩ := (hcover l).mp hl
        exact congrFun he i
      · intro he
        exact funext (fun i => he (g i) (hout i))
    simp only [bank, restrictToFibre, mem_filter]
    change (_ ∧ project y = project x) ↔ _
    rw [h]
    tauto
  have hrepr (S : Finset (Q 9)) (p : Q 4) :
      bank S p = (restrictToFibre S A (lift p)).filter (fun y => parity y = b) := by
    simpa only [hproj] using hbank S (lift p)
  have hflip (p : Q 4) (i : Fin 4) :
      project (BalancedCriticalSpectrum.flip (lift p) (g i)) = BalancedCriticalSpectrum.flip p i := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [project, hcoord]
    · simp [project, BalancedCriticalSpectrum.flip, hl, g.injective.ne hl, hcoord]
  have hfibre (p : Q 4) : (bank univ p).card = 16 := by
    rw [hrepr]
    exact five_axis_parity_fibre_card e (lift p) b
  have hholes (S : Finset (Q 9)) (p : Q 4) (z : Q 9) (hz : project z = p) :
      ((restrictToFibre univ A z).filter (fun x => parity x = b ∧ x ∉ S)).card =
        16 - (bank S p).card := by
    let H := (restrictToFibre univ A z).filter (fun x => parity x = b ∧ x ∉ S)
    have hS : (bank univ p).filter (fun x => x ∈ S) = bank S p := by
      ext x
      simp [bank]
      tauto
    have hH : (bank univ p).filter (fun x => x ∉ S) = H := by
      rw [← hz, hbank]
      ext x
      simp [H, restrictToFibre]
      tauto
    have hsum := card_filter_add_card_filter_not (s := bank univ p) (fun x => x ∈ S)
    rw [hS, hH, hfibre p] at hsum
    change H.card = 16 - (bank S p).card
    omega
  have hbankC (S : Finset (Q 9)) (p : Q 4) : (bank S p).card ≤ 16 := by
    have hs : bank S p ⊆ bank univ p := by
      intro x hx
      obtain ⟨hxS, hxp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxS).2⟩, hxp⟩
    exact (card_le_card hs).trans (hfibre p).le
  have htally (S : Finset (Q 9)) :
      (S.filter (fun x => parity x = b)).card = ∑ p, (bank S p).card :=
    card_eq_sum_card_fiberwise (f := project) (fun _ _ => mem_univ _)
  have hedgetally (S : Finset (Q 9)) :
      (freeEdges S (S.filter (fun x => parity x = b)) A).card =
        ∑ p, (freeEdges S (bank S p) A).card := by
    rw [card_eq_sum_card_fiberwise (f := fun v : Q 9 × Fin 9 => project v.1)
      (t := (univ : Finset (Q 4))) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro p _
    congr 1
    ext v
    constructor
    · intro h
      obtain ⟨hv, hp⟩ := mem_filter.mp h
      obtain ⟨hpair, he⟩ := mem_filter.mp hv
      obtain ⟨hs, ha⟩ := mem_product.mp hpair
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hs, hp⟩, ha⟩, he⟩
    · intro h
      obtain ⟨hpair, he⟩ := mem_filter.mp h
      obtain ⟨hv, ha⟩ := mem_product.mp hpair
      obtain ⟨hs, hp⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs, ha⟩, he⟩, hp⟩
  rw [htally C, htally D, ← sum_add_distrib] at htotal
  rw [hedgetally C, hedgetally D, ← sum_add_distrib] at hedges
  change 129 ≤ ∑ p, occ p at htotal
  change 215 ≤ ∑ p, edges p at hedges
  have hmixed := (Q9InactiveContactFibre.five_axis_fibre_counts b e g hcover hsep
    hinside hj hk hjk hmissing (by rw [htally C, htally D, ← sum_add_distrib]; exact htotal)).1
  change M.card ≤ 11 at hmixed
  have hdis : Disjoint P M := disjoint_left.mpr (by
    intro p hp hm
    have hm' := (mem_filter.mp hm).2
    rcases (mem_filter.mp hp).2 with hp' | hp'
    · exact hm'.2.ne_empty hp'.2
    · exact hm'.1.ne_empty hp'.1)
  have hparts (f : Q 4 → ℕ) (hzero : ∀ p,
      bank C p = ∅ → bank D p = ∅ → f p = 0) :
      (∑ p, f p) = (∑ p ∈ M, f p) + ∑ p ∈ P, f p := by
    rw [← sum_union hdis.symm]
    symm
    apply sum_subset (subset_univ _)
    intro p _ hp
    have hnM : p ∉ M := fun hm => hp (mem_union_left _ hm)
    have hnP : p ∉ P := fun hh => hp (mem_union_right _ hh)
    apply hzero
    · by_contra he
      by_cases hD : bank D p = ∅
      · exact hnP (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨nonempty_iff_ne_empty.mpr he, hD⟩⟩)
      · exact hnM (mem_filter.mpr ⟨mem_univ _, nonempty_iff_ne_empty.mpr he,
          nonempty_iff_ne_empty.mpr hD⟩)
    · by_contra he
      by_cases hC : bank C p = ∅
      · exact hnP (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hC, nonempty_iff_ne_empty.mpr he⟩⟩)
      · exact hnM (mem_filter.mpr ⟨mem_univ _, nonempty_iff_ne_empty.mpr hC,
          nonempty_iff_ne_empty.mpr he⟩)
  rw [hparts occ (by intro p hC hD; simp [occ, hC, hD])] at htotal
  rw [hparts edges (by intro p hC hD; simp [edges, freeEdges, hC, hD])] at hedges
  have hmoccOne (p : Q 4) (hp : p ∈ M) : occ p ≤ 6 := by
    obtain ⟨ha, hD⟩ := (mem_filter.mp hp).2
    rw [hrepr] at ha hD
    change (bank C p).card + (bank D p).card ≤ 6
    rw [hrepr C, hrepr D]
    exact Q9InactiveContactFibre.mixed_five_axis_fibre_capacity b (lift p) e hsep hinside ha hD
  have hmedgeOne (p : Q 4) (hp : p ∈ M) : edges p ≤ 15 := by
    obtain ⟨ha, hD⟩ := (mem_filter.mp hp).2
    rw [hrepr] at ha hD
    change (freeEdges C (bank C p) A).card + (freeEdges D (bank D p) A).card ≤ 15
    rw [hrepr C, hrepr D]
    exact Q9InactiveContactFibre.mixed_five_axis_fibre_edge_capacity b (lift p) e hsep
      hinside hc hd hc3 hd3 ha hD
  have hmocc : (∑ p ∈ M, occ p) ≤ 6 * M.card := by
    simpa [Nat.mul_comm] using sum_le_sum hmoccOne
  have hmedges : (∑ p ∈ M, edges p) ≤ 15 * M.card := by
    simpa [Nat.mul_comm] using sum_le_sum hmedgeOne
  have hone (S T : Finset (Q 9)) (p : Q 4) (i : Fin 4)
      (hmj : ({g i, j} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
      (hmk : ({g i, k} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
      (hs : (bank S (BalancedCriticalSpectrum.flip p i)).Nonempty) : (bank T p).card ≤ 14 := by
    rw [← hflip p i, hbank S] at hs
    rw [hrepr T]
    simpa using Q9InactiveContactFibre.adjacent_fibre_two_holes b (BalancedCriticalSpectrum.flip (lift p) (g i)) e
      (hout i) hj hk hjk hmj hmk hs
  have hnear (p : Q 4) (hp : p ∈ P) (i : Fin 4) (hm : BalancedCriticalSpectrum.flip p i ∈ M) : 2 ≤ holes p := by
    obtain ⟨hmC, hmD⟩ := (mem_filter.mp hm).2
    have hab := hmissing _ (hout i)
    rcases (mem_filter.mp hp).2 with hp' | hp'
    · rw [minimumDisplacements_swap_two C D b] at hab
      have h := hone D C p i hab.1 hab.2 hmD
      simp only [holes, occ, hp'.2, card_empty, Nat.add_zero]
      omega
    · have h := hone C D p i hab.1 hab.2 hmC
      simp only [holes, occ, hp'.1, card_empty, Nat.zero_add]
      omega
  have hslots (p : Q 4) (hp : p ∈ P) : occ p ≤ 16 := by
    rcases (mem_filter.mp hp).2 with hp' | hp'
    · simpa [occ, hp'.2] using hbankC C p
    · simpa [occ, hp'.1] using hbankC D p
  have hhole : (∑ p ∈ P, holes p) + (∑ p ∈ P, occ p) = 16 * P.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ p ∈ P, 16 := sum_congr rfl (by
        intro p hp
        exact Nat.sub_add_cancel (hslots p hp))
      _ = _ := by simp [Nat.mul_comm]
  have hsmallBank (S : Finset (Q 9)) (p : Q 4)
      (h3 : ∀ x ∈ S, (directions S x).card ≤ 3)
      (hsmall : 16 - (bank S p).card ≤ 3) :
      (freeEdges S (bank S p) A).card ≤ 6 * (16 - (bank S p).card - 1) := by
    have hh := hholes S p (lift p) (hproj p)
    have hf := few_holes_bound_freeEdges S A hA (lift p) b h3 (hh.trans_le hsmall)
    change (freeEdges S ((restrictToFibre S A (lift p)).filter _) A).card ≤ 6 * (_ - 1) at hf
    rw [← hrepr S p, hh] at hf
    exact hf
  have hdegBank (S : Finset (Q 9)) (p : Q 4) (h3 : ∀ x ∈ S, (directions S x).card ≤ 3) :
      (freeEdges S (bank S p) A).card ≤ 3 * (bank S p).card :=
    freeEdges_le_degree_sum (fun x hx => h3 x (mem_filter.mp (mem_filter.mp hx).1).1)
  have hsmall (p : Q 4) (hp : p ∈ P) (hh : holes p ≤ 3) : edges p ≤ 6 * (holes p - 1) := by
    rcases (mem_filter.mp hp).2 with hp' | hp'
    · simpa [edges, holes, occ, freeEdges, hp'.2] using
        hsmallBank C p hc3 (by simpa [holes, occ, hp'.2] using hh)
    · simpa [edges, holes, occ, freeEdges, hp'.1] using
        hsmallBank D p hd3 (by simpa [holes, occ, hp'.1] using hh)
  have hdeg (p : Q 4) (hp : p ∈ P) : edges p ≤ 3 * (16 - holes p) := by
    have hr : 16 - holes p = occ p := by have := hslots p hp; simp only [holes]; omega
    rw [hr]
    rcases (mem_filter.mp hp).2 with hp' | hp'
    · simpa [edges, occ, freeEdges, hp'.2] using hdegBank C p hc3
    · simpa [edges, occ, freeEdges, hp'.1] using hdegBank D p hd3
  have hoccupancy :
      129 + deficit + (∑ p ∈ P, holes p) ≤ 6 * M.card + 16 * P.card := by
    have hfill := Nat.sub_add_cancel hmocc
    change deficit + (∑ p ∈ M, occ p) = 6 * M.card at hfill
    omega
  have hbudget : 215 + loss ≤ 15 * M.card + ∑ p ∈ P, edges p := by
    have hfill := Nat.sub_add_cancel hmedges
    change loss + (∑ p ∈ M, edges p) = 15 * M.card at hfill
    omega
  have hlineBank (S : Finset (Q 9)) (p : Q 4) (hbal : BalancedCriticalSpectrum.IsBalanced S)
      (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3) :
      (freeEdges S (bank S p) A).card ≤ 5 * (16 - (bank S p).card) + 1 := by
    have h := (five_axis_hole_linear_bound S e (hout 0) (lift p) b hbal hdeg).1
    change (freeEdges S ((restrictToFibre S A (lift p)).filter _) A).card ≤
      5 * ((restrictToFibre univ A (lift p)).filter _).card + 1 at h
    have hh := hholes S p (lift p) (hproj p)
    rw [← hrepr S p, hh] at h
    exact h
  have hline (p : Q 4) (hp : p ∈ P) : edges p ≤ 5 * holes p + 1 := by
    rcases (mem_filter.mp hp).2 with hp' | hp'
    · simpa [edges, holes, occ, freeEdges, hp'.2] using hlineBank C p hc hc3
    · simpa [edges, holes, occ, freeEdges, hp'.1] using hlineBank D p hd hd3
  have hboundBank (S T : Finset (Q 9)) (p : Q 4) (q : Fin 4)
      (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y)
      (hbal : BalancedCriticalSpectrum.IsBalanced T)
      (hdeg : ∀ x ∈ T, (directions T x).card ≤ 3)
      (hmj : ({g q, j} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
      (hmk : ({g q, k} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
      (hs : (bank S (BalancedCriticalSpectrum.flip p q)).Nonempty) :
      (freeEdges T (bank T p) A).card ≤ F (16 - (bank T p).card) := by
    obtain ⟨x, hx⟩ := hs
    obtain ⟨hxp, hxq⟩ := mem_filter.mp hx
    obtain ⟨hxS, hxb⟩ := mem_filter.mp hxp
    have hprojFlip : project (BalancedCriticalSpectrum.flip x (g q)) = p := by
      funext l
      have hcoord := congrFun hxq l
      change x (g l) = BalancedCriticalSpectrum.flip p q l at hcoord
      by_cases hl : l = q
      · subst l
        simpa [project] using congrArg Bool.not hcoord
      · simpa [project, BalancedCriticalSpectrum.flip, hl, g.injective.ne hl] using hcoord
    have hb := (Q9ExposedFibreEdgeCapacity.adjacent_fibre_exposed_edge_capacity
      b hxS hxb hST e (hout q) hj hk hjk hmj hmk hbal hdeg).2.2
    change (freeEdges T ((restrictToFibre T A (BalancedCriticalSpectrum.flip x (g q))).filter _) A).card ≤
      F (((restrictToFibre univ A (BalancedCriticalSpectrum.flip x (g q))).filter _).card) at hb
    rw [← hbank T (BalancedCriticalSpectrum.flip x (g q)), hprojFlip, hholes T p (BalancedCriticalSpectrum.flip x (g q)) hprojFlip] at hb
    exact hb
  have hstrongBoundary (p : Q 4) (hp : p ∈ P)
      (hm : ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M) : edges p ≤ F (holes p) := by
    obtain ⟨i, hi⟩ := hm
    obtain ⟨hmC, hmD⟩ := (mem_filter.mp hi).2
    have hfs := hmissing _ (hout i)
    rcases (mem_filter.mp hp).2 with hp' | hp'
    · rw [minimumDisplacements_swap_two C D b] at hfs
      have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) :
          2 ≤ hammingDist x y := by rw [hammingDist_comm]; exact hsep y hy x hx
      simpa [edges, holes, occ, freeEdges, hp'.2] using
        hboundBank D C p i hsep' hc hc3 hfs.1 hfs.2 hmD
    · simpa [edges, holes, occ, freeEdges, hp'.1] using
        hboundBank C D p i hsep hd hd3 hfs.1 hfs.2 hmC
  have hboundary (p : Q 4) (hp : p ∈ P)
      (hm : ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M) : edges p + 6 ≤ 5 * holes p := by
    have hb := hstrongBoundary p hp hm
    obtain ⟨i, hi⟩ := hm
    have htwo := hnear p hp i hi
    by_cases h2 : holes p = 2
    · simp only [F, if_pos h2] at hb
      omega
    by_cases h5 : holes p = 5
    · simp only [F, if_neg h2, if_pos h5] at hb
      omega
    simp only [F, if_neg h2, if_neg h5] at hb
    have hlinear : edges p ≤ 5 * holes p - 6 := hb.trans (min_le_left _ _)
    omega
  have hlargeBank (S T : Finset (Q 9)) (p : Q 4) (i : Fin 4)
      (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y)
      (hmask : ∀ U ∈ minimumDisplacements S T b 2, ¬ U ⊆ A)
      (hbal : BalancedCriticalSpectrum.IsBalanced T)
      (hdg : ∀ x ∈ T, (directions T x).card ≤ 3)
      (hmj : ({g i, j} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
      (hmk : ({g i, k} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
      (hS : (bank S (BalancedCriticalSpectrum.flip p i)).card = 5) (hT : (bank T (BalancedCriticalSpectrum.flip p i)).Nonempty) :
      (freeEdges T (bank T p) A).card + 27 ≤ 5 * (16 - (bank T p).card) := by
    rw [← hflip p i, hbank] at hS hT
    have hh := adjacent_fibre_five_point_edge_deficit b (BalancedCriticalSpectrum.flip (lift p) (g i)) e
      (hout i) hj hk hjk hmj hmk hST hmask hbal hdg hT hS
    rw [BalancedCriticalSpectrum.flip_flip] at hh
    change (freeEdges T ((restrictToFibre T A (lift p)).filter _) A).card + 27 ≤
      5 * (16 - ((restrictToFibre T A (lift p)).filter _).card) at hh
    rwa [← hrepr T] at hh
  have hlargeSubset : largeExposure ⊆ P.filter (fun p => ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M) := by
    intro p hp
    obtain ⟨hpP, i, hi, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpP, i, hi⟩
  have hstrong (p : Q 4) (hp : p ∈ largeExposure) : edges p + 27 ≤ 5 * holes p := by
    obtain ⟨hpP, i, hi, hside⟩ := mem_filter.mp hp
    obtain ⟨hmC, hmD⟩ := (mem_filter.mp hi).2
    have hfs := hmissing _ (hout i)
    rcases (mem_filter.mp hpP).2 with hp' | hp'
    · rw [minimumDisplacements_swap_two C D b] at hfs
      have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) :
          2 ≤ hammingDist x y := by rw [hammingDist_comm]; exact hsep y hy x hx
      have hmask' (U : Finset (Fin 9)) (hU : U ∈ minimumDisplacements D C b 2) :
          ¬ U ⊆ A := hinside U (by simpa only [minimumDisplacements_swap_two D C b] using hU)
      have hm : (bank D (BalancedCriticalSpectrum.flip p i)).card = 5 :=
        hside.elim And.right (fun h => (h.1.ne_empty hp'.2).elim)
      simpa [edges, holes, occ, freeEdges, hp'.2] using
        hlargeBank D C p i hsep' hmask' hc hc3 hfs.1 hfs.2 hm hmC
    · have hm : (bank C (BalancedCriticalSpectrum.flip p i)).card = 5 :=
        hside.elim (fun h => (h.1.ne_empty hp'.1).elim) And.right
      simpa [edges, holes, occ, freeEdges, hp'.1] using
        hlargeBank C D p i hsep hinside hd hd3 hfs.1 hfs.2 hm hmD
  constructor
  · intro hpure
    have hm11 := five_pure_forces_eleven_mixed P M holes edges hpure hmixed hdis hnear
      (by omega) (by omega) hsmall hdeg
    have h := mixed_fibre_deficit_with_large_bank_exposure P M largeExposure holes edges
      (by omega) hdis deficit loss hoccupancy hbudget hline hboundary hlargeSubset hstrong
    have hw : 5 * deficit + loss ≤ 12 := by omega
    have hno : largeExposure = ∅ := card_eq_zero.mp (show largeExposure.card = 0 by omega)
    refine ⟨hm11, hw, ?_, hno⟩
    intro p hp
    have hd1 : 6 - occ p ≤ deficit := by
      have he : (∑ q ∈ M, (6 - occ q)) = deficit := by
        rw [Finset.sum_tsub_distrib _ hmoccOne]
        simp [deficit, Nat.mul_comm]
      rw [← he]
      exact single_le_sum (fun q _ => Nat.zero_le (6 - occ q)) hp
    have hl1 : 15 - edges p ≤ loss := by
      have he : (∑ q ∈ M, (15 - edges q)) = loss := by
        rw [Finset.sum_tsub_distrib _ hmedgeOne]
        simp [loss, Nat.mul_comm]
      rw [← he]
      exact single_le_sum (fun q _ => Nat.zero_le (15 - edges q)) hp
    have hcdeg := hdegBank C p hc3
    have hddeg := hdegBank D p hd3
    change _ ≤ 3 * (bank C p).card at hcdeg
    change _ ≤ 3 * (bank D p).card at hddeg
    have hedge : edges p ≤ 3 * occ p := by dsimp [edges, occ]; omega
    omega
  · intro hpure
    have hm10 := (six_pure_fibre_capacity P M holes edges hpure hdis deficit loss
      (by simpa [hpure] using hoccupancy) hbudget hline hboundary).1
    have h := mixed_fibre_deficit_with_large_bank_exposure P M largeExposure holes edges
      (by omega) hdis deficit loss hoccupancy hbudget hline hboundary hlargeSubset hstrong
    have hdefSum : (∑ p ∈ M, (6 - occ p)) = deficit := by
      rw [Finset.sum_tsub_distrib _ hmoccOne]
      simp [deficit, Nat.mul_comm]
    have hedSum : (∑ p ∈ M, (15 - edges p)) = loss := by
      rw [Finset.sum_tsub_distrib _ hmedgeOne]
      simp [loss, Nat.mul_comm]
    let underfilled (p : Q 4) : ℕ := if occ p < 6 then 1 else 0
    have hsub (p : Q 4) (hp : p ∈ M) : underfilled p ≤ 6 - occ p := by
      by_cases h : occ p < 6
      · simp only [underfilled, ite_eq_left h]
        omega
      · simp [underfilled, h]
    have hdegree (p : Q 4) : edges p ≤ 3 * occ p := by
      have hc' := hdegBank C p hc3
      have hd' := hdegBank D p hd3
      dsimp [edges, occ]
      omega
    have hfloor : 3 * (deficit - (M.filter (fun p => occ p < 6)).card) ≤ loss := by
      calc
        _ = ∑ p ∈ M, 3 * ((6 - occ p) - underfilled p) := by
          rw [← mul_sum, sum_tsub_distrib _ hsub, hdefSum]
          simp only [underfilled, sum_boole, Nat.cast_id]
        _ ≤ ∑ p ∈ M, (15 - edges p) := by
          apply sum_le_sum
          intro p hp
          have he := hdegree p
          by_cases hsmall : occ p < 6
          · simp only [underfilled, ite_eq_left hsmall]
            omega
          · simp [underfilled, hsmall]
            omega
        _ = loss := hedSum
    have hstar (hlarge : 35 ≤ 5 * deficit + loss + 21 * largeExposure.card) :
        ∃ p ∈ P, ∀ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ P := by
      have hs := h.2
      let I := P.filter (fun p => ¬ ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M)
      change _ ≤ 74 * P.card + 45 * M.card + 7 * I.card at hs
      have hI : I.Nonempty := card_pos.mp (by omega)
      have hspace : P ∪ M = univ := by
        apply eq_of_subset_of_card_le (subset_univ _)
        rw [card_union_of_disjoint hdis, hpure, hm10]
        decide
      obtain ⟨p, hp⟩ := hI
      obtain ⟨hpP, hpM⟩ := mem_filter.mp hp
      refine ⟨p, hpP, fun i => ?_⟩
      have hu : BalancedCriticalSpectrum.flip p i ∈ P ∪ M := hspace ▸ mem_univ _
      exact (mem_union.mp hu).resolve_right (fun hi => hpM ⟨i, hi⟩)
    suffices hno : ∀ p ∈ P, ¬ ∀ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ P by
      refine ⟨hm10, ?_, hfloor, hno⟩
      by_contra! hlarge
      obtain ⟨p, hp, hN⟩ := hstar (by omega)
      exact hno p hp hN
    intro p hp hN
    let U := C ∪ D
    have hCD : Disjoint C D := disjoint_left.mpr (fun x hx hy => by
      have h := hsep x hx x hy
      simp at h)
    have hnCD (x : Q 9) (i : Fin 9) (hx : x ∈ C) : BalancedCriticalSpectrum.flip x i ∉ D := by
      intro hy
      have h := hsep x hx _ hy
      rw [BalancedCriticalSpectrum.flip_adj] at h
      omega
    have hnDC (x : Q 9) (i : Fin 9) (hx : x ∈ D) : BalancedCriticalSpectrum.flip x i ∉ C := by
      intro hy
      have h := hsep _ hy x hx
      rw [hammingDist_comm, BalancedCriticalSpectrum.flip_adj] at h
      omega
    have hbankUnion (q : Q 4) : bank U q = bank C q ∪ bank D q := by
      ext x
      simp only [U, bank, mem_filter, mem_union]
      tauto
    have hsumOcc (q : Q 4) : (bank U q).card = occ q := by
      rw [hbankUnion, card_union_of_disjoint]
      exact disjoint_left.mpr fun x hx hy => disjoint_left.mp hCD
        (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp (mem_filter.mp hy).1).1
    have hfree (S T : Finset (Q 9))
        (hoff : ∀ x : Q 9, ∀ i : Fin 9, x ∈ S → BalancedCriticalSpectrum.flip x i ∉ T) :
        freeEdges (S ∪ T) (bank S p) A = freeEdges S (bank S p) A := by
      ext v
      simp only [freeEdges, mem_filter, mem_union]
      exact and_congr_right fun hv =>
        or_iff_left (hoff v.1 v.2 (mem_filter.mp (mem_filter.mp (mem_product.mp hv).1).1).1)
    have hcentreCard : (freeEdges U (bank U p) A).card = edges p := by
      change (freeEdges (C ∪ D) (bank U p) A).card = edges p
      rw [hbankUnion]
      rcases (mem_filter.mp hp).2 with hp' | hp'
      · rw [hp'.2, union_empty, hfree C D hnCD]
        simp [edges, freeEdges, hp'.2]
      · rw [hp'.1, empty_union, union_comm C D, hfree D C hnDC]
        simp [edges, freeEdges, hp'.1]
    have hdir (x : Q 9) (hx : x ∈ U) : (directions U x).card = 3 := by
      rcases mem_union.mp hx with hx | hx
      · have he : directions U x = directions C x := by
          ext i
          simp only [mem_directions, U, mem_union]
          exact or_iff_left (hnCD x i hx)
        rw [he]
        exact regular_directions C hrC hx
      · have he : directions U x = directions D x := by
          ext i
          simp only [mem_directions, U, mem_union]
          exact or_iff_right (hnDC x i hx)
        rw [he]
        exact regular_directions D hrD hx
    have hP (q : Q 4) (hq : q ∈ P) (hne : q ≠ p) :
        ∃ i : Fin 4, BalancedCriticalSpectrum.flip q i ∈ M := by
      have hi := at_most_one_pure_interior P M hdis (by omega)
      by_contra hqM
      have hpM : ¬∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M :=
        fun ⟨i, hi⟩ => disjoint_left.mp hdis (hN i) hi
      exact (not_lt_of_ge hi) (one_lt_card_iff.mpr
        ⟨q, p, mem_filter.mpr ⟨hq, hqM⟩, mem_filter.mpr ⟨hp, hpM⟩, hne⟩)
    have hneq (i : Fin 4) : BalancedCriticalSpectrum.flip p i ≠ p := by
      intro he
      have h := congrFun he i
      cases hi : p i <;> simp [BalancedCriticalSpectrum.flip, hi] at h
    let N := univ.map (⟨BalancedCriticalSpectrum.flip p, flip_injective p⟩ : Fin 4 ↪ Q 4)
    have hNsub : insert p N ⊆ P := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hp
      · obtain ⟨i, _, rfl⟩ := mem_map.mp hq
        exact hN i
    have hpN : p ∉ N := by
      intro h
      obtain ⟨i, _, hi⟩ := mem_map.mp h
      exact hneq i hi
    have hcard : (P \ insert p N).card = 1 := by
      rw [card_sdiff_of_subset hNsub, card_insert_of_notMem hpN, card_map, card_univ, hpure]
      decide
    obtain ⟨q, hq⟩ := card_eq_one.mp hcard
    have hqp := mem_sdiff.mp (show q ∈ P \ insert p N by rw [hq]; simp)
    obtain ⟨i, hi⟩ := hP q hqp.1 (fun h => hqp.2 (h ▸ mem_insert_self _ _))
    have hqHoles := hnear q hqp.1 i hi
    let L := (restrictToFibre U A (lift p)).filter (fun x => parity x = b)
    let Y := (restrictToFibre univ A (lift p)).filter (fun y => parity y = !b)
    let T := Y.filter (fun y => y ∈ U)
    let H (i : Fin 4) := (restrictToFibre univ A (BalancedCriticalSpectrum.flip (lift p) (g i))).filter
      (fun x => parity x = b ∧ x ∉ U)
    let W (i : Fin 4) := (H i).filter (fun x => BalancedCriticalSpectrum.flip x (g i) ∉ T)
    let r (x : Q 9) := (A.filter (fun j => BalancedCriticalSpectrum.flip x j ∈ U)).card
    let hNear (i : Fin 4) := holes (BalancedCriticalSpectrum.flip p i)
    let uNear (i : Fin 4) := (W i).card
    have hLbank : L = bank U p := (hrepr U p).symm
    have hLcard : L.card = 16 - holes p := by
      rw [hLbank, hsumOcc]
      have := hslots p hp
      dsimp only [holes]
      omega
    have hEcard : (freeEdges U L A).card = edges p := by rw [hLbank, hcentreCard]
    have hH (i : Fin 4) : (H i).card = hNear i := by
      have he := hholes U (BalancedCriticalSpectrum.flip p i) (BalancedCriticalSpectrum.flip (lift p) (g i)) (hflip p i)
      rw [hsumOcc] at he
      exact he
    obtain ⟨hlocal, hhits, hrow, hhitBound, hdegree, hsumr, _⟩ :=
      Q9FibreStarIncidence.fibre_star_outside_incidence U hdir e g hcover (lift p) b
    change 9 * L.card + 5 * T.card + (∑ j, (6 - (H j).card) * uNear j) ≤
      5 * (∑ j, (H j).card) at hlocal
    simp_rw [hLcard, hH] at hlocal
    change (∑ j, ((H j).card - uNear j)) = (freeEdges U L A).card + T.card at hhits
    simp_rw [hH, hEcard] at hhits
    change ∀ j, (H j).card - uNear j ≤ T.card at hhitBound
    simp_rw [hH] at hhitBound
    change (freeEdges U L A).card ≤ 3 * T.card at hdegree
    rw [hEcard] at hdegree
    change (∑ x ∈ L, r x) = (freeEdges U L A).card at hsumr
    rw [hEcard] at hsumr
    have hrow' (x : Q 9) (hx : x ∈ L) :
        3 - r x ≤ (univ.filter (fun j : Fin 4 => 3 - r x ≤ uNear j)).card := by
      have h := hrow x hx
      change 3 - r x ≤ (univ.filter (fun j : Fin 4 =>
        BalancedCriticalSpectrum.flip x (g j) ∈ U ∧ 3 - r x ≤ uNear j)).card at h
      exact h.trans (card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.2⟩))
    have hnearExposed (v : Fin 4) : ∃ j : Fin 4, BalancedCriticalSpectrum.flip (BalancedCriticalSpectrum.flip p v) j ∈ M :=
      hP (BalancedCriticalSpectrum.flip p v) (hN v) (hneq v)
    have hnearHoles (v : Fin 4) : 2 ≤ hNear v := by
      obtain ⟨j, hj⟩ := hnearExposed v
      exact hnear (BalancedCriticalSpectrum.flip p v) (hN v) j hj
    have hqPN : q ∉ insert p N := hqp.2
    have hset : insert q (insert p N) = P := by
      apply eq_of_subset_of_card_le (insert_subset hqp.1 hNsub)
      rw [card_insert_of_notMem hqPN, card_insert_of_notMem hpN, card_map, card_univ, hpure]
      decide
    have hholesP : (∑ x ∈ P, holes x) = holes q + (holes p + ∑ j, hNear j) := by
      rw [← hset, sum_insert hqPN, sum_insert hpN]
      simp [N, hNear, sum_map]
    have hholesBudget := hoccupancy
    rw [hm10, hpure, hholesP] at hholesBudget
    have hbudget27 : holes p + holes q + (∑ j, hNear j) ≤ 27 := by omega
    have hcapEq (k : ℕ) : F k = Q9StarDeficitArithmetic.boundaryCap k := rfl
    have hqEdges := hstrongBoundary q hqp.1 ⟨i, hi⟩
    rw [hcapEq] at hqEdges
    have hNedges : (∑ j : Fin 4, edges (BalancedCriticalSpectrum.flip p j)) ≤
        ∑ j, Q9StarDeficitArithmetic.boundaryCap (hNear j) := by
      apply sum_le_sum
      intro j _
      simpa only [← hcapEq, hNear] using hstrongBoundary (BalancedCriticalSpectrum.flip p j) (hN j) (hnearExposed j)
    have hsumEdges : (∑ x ∈ P, edges x) =
        edges q + (edges p + ∑ j : Fin 4, edges (BalancedCriticalSpectrum.flip p j)) := by
      rw [← hset, sum_insert hqPN, sum_insert hpN]
      simp [N, sum_map]
    have h65 := hbudget
    rw [hm10, hsumEdges] at h65
    have hglobal : 65 ≤ edges p + Q9StarDeficitArithmetic.boundaryCap (holes q) +
        ∑ j, Q9StarDeficitArithmetic.boundaryCap (hNear j) := by omega
    have hcHoles : holes p ≤ 15 := by
      have hpPos : 0 < occ p := by
        rcases (mem_filter.mp hp).2 with hp' | hp'
        · exact Nat.lt_of_lt_of_le (card_pos.mpr hp'.1) (Nat.le_add_right _ _)
        · exact Nat.lt_of_lt_of_le (card_pos.mpr hp'.2) (Nat.le_add_left _ _)
      dsimp only [holes]
      omega
    refine Q9StarDeficitArithmetic.no_pure_star
      (holes p) (holes q) T.card (edges p) hNear uNear
      hcHoles hqHoles hnearHoles hbudget27 hdegree hhits.symm hhitBound hlocal hglobal ?_
    intro a ha _ hfew
    have hle := Q9StarDeficitArithmetic.edgeLower_of_row L r uNear hrow' ha hfew
    rw [hLcard, hsumr] at hle
    exact hle

#print axioms triangle_complement_mixed_fibre_deficits

end Q9MixedFibreDeficits
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
