/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SevenPureSaturationConsumer
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Joint occupancy and double-flip packing rule out opposite pure edges. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.FiveCubeBalancedFibreCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MixedFibreOccupancy
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9OppositePureTwoStep
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TransverseEdgeProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9BichromaticTransversePaths
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SaturatedPureFibre
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SevenPureSaturation
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PurePairInvariance
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourBankShellOrbit
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SmallTransverseNeighbourhood

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9PureTransverseRow

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9InteriorBichromaticOrbits
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SevenPureLeafReceivers

/-! Joint occupancy and transverse incidence in seven-pure configurations. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SevenPureSaturationConsumer

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip flip_flip)
open BalancedCubeComponentBoundary (directions flip_injective)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (freeEdges restrictToFibre sameFibre)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9FibreTransverseDegree (parityBank transverseDegree transverseDegree_add_freeEdges)
open Q9SmallTransverseNeighbourhood (neighbourhood)
open Q9MonochromaticProfiles
open ComponentBoundary.PureTransverseRow (empty_bank_row_coupling)
open private closedPattern mixed_five_axis_fibre_shape from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private mem_closedPattern_symm large_bank_pattern_sum_le chosen_colour_sum_upper
  no_interior_large_bank_pattern_sum_le from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SmallTransverseNeighbourhood
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private at_most_one_pure_interior from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram

set_option maxHeartbeats 4000000 in
open Classical in
/-- In the seven-pure, nine-mixed contact geometry, joint occupancy permits
at most one large exposure and excludes all opposite-colour pure edges. If all
pure banks omit one colour, that colour has at most sixty-six vertices. Equality
forces a pure pattern whose four transverse neighbours are pure. -/
theorem seven_pure_restrictions {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (lift : Q 4 → Q 9) (hproj : ∀ p, (fun i => lift p (g i)) = p)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ V ∈ minimumDisplacements C D b 2, ¬ V ⊆ univ.map e)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hregC : ∀ x ∈ C, (directions C x).card = 3)
    (hregD : ∀ x ∈ D, (directions D x).card = 3)
    (hsize : C.card + D.card = 258)
    (hDpar : 2 * (D.filter (fun x => parity x = b)).card = D.card)
    (hDmultiple : 6 ∣ D.card)
    (hnoD : ∀ x, (directions D x).card ≠ 1) :
    let project (x : Q 9) : Q 4 := fun i => x (g i)
    let bank (S : Finset (Q 9)) (p : Q 4) :=
      (S.filter (fun x => parity x = b)).filter (fun x => project x = p)
    let M := univ.filter (fun p => (bank C p).Nonempty ∧ (bank D p).Nonempty)
    let P := univ.filter (fun p => ((bank C p).Nonempty ∧ bank D p = ∅) ∨
      (bank C p = ∅ ∧ (bank D p).Nonempty))
    let largeExposure := P.filter (fun p => ∃ i : Fin 4, flip p i ∈ M ∧
      (((bank C p).Nonempty ∧ (bank D (flip p i)).card = 5) ∨
        ((bank D p).Nonempty ∧ (bank C (flip p i)).card = 5)))
    let A := univ.map e
    let occ (p : Q 4) := (bank C p).card + (bank D p).card
    let edges (p : Q 4) := (freeEdges C (bank C p) A).card + (freeEdges D (bank D p) A).card
    let holes (p : Q 4) := 16 - occ p
    let U := C ∪ D
    let deficit := 6 * M.card - ∑ p ∈ M, occ p
    let loss := 15 * M.card - ∑ p ∈ M, edges p
    Disjoint P M → P.card = 7 → M.card = 9 →
    129 = (∑ p ∈ M, occ p) + ∑ p ∈ P, occ p →
    (∀ p ∈ M, occ p ≤ 6) →
    129 + deficit + (∑ p ∈ P, holes p) ≤ 6 * M.card + 16 * P.card →
    215 + loss ≤ 15 * M.card + ∑ p ∈ P, edges p →
    (∀ p ∈ P, edges p ≤ 5 * holes p + 1) →
    (∀ p ∈ P, (∃ i : Fin 4, flip p i ∈ M) → edges p + 6 ≤ 5 * holes p) →
    largeExposure ⊆ P.filter (fun p => ∃ i : Fin 4, flip p i ∈ M) →
    (∀ p ∈ largeExposure, edges p + 27 ≤ 5 * holes p) →
    (∀ p ∈ largeExposure, occ p ≤ 8) →
    (∀ p ∈ P, occ p ≤ 16) →
    Disjoint C D →
    (∀ x : Q 9, ∀ i : Fin 9, x ∈ C → flip x i ∉ D) →
    (∀ x : Q 9, ∀ i : Fin 9, x ∈ D → flip x i ∉ C) →
    (∀ p, bank U p = bank C p ∪ bank D p) →
    (∀ p, (bank U p).card = occ p) →
    (∀ x ∈ U, (directions U x).card = 3) →
    largeExposure.card ≤ 1 ∧
      (∀ (p : Q 4) (i : Fin 4), p ∈ P → flip p i ∈ P →
        (bank C p).Nonempty → (bank D (flip p i)).Nonempty → False) ∧
      ((∀ q ∈ P, bank D q = ∅) → D.card ≤ 66 ∧
        (D.card = 66 → ∃ p ∈ P, (∀ i : Fin 4, flip p i ∈ P) ∧
          HasProfile P (fun q => (bank D q).card) p)) ∧
      ((∀ p ∈ P, ∃ i : Fin 4, flip p i ∈ M) →
        (P.filter (fun p => (bank C p).Nonempty)).card ≤ 1 ∨
          (P.filter (fun p => (bank D p).Nonempty)).card ≤ 1) ∧
      (∀ p ∈ P, (∀ i : Fin 4, flip p i ∈ P) → occ p ≤ 13 ∧
        occ p + (restrictToFibre U A (lift p)).card ≤ 30) ∧
      ((∃ p ∈ P, (bank C p).Nonempty) → (∃ p ∈ P, (bank D p).Nonempty) →
        ∀ p ∈ P, ¬ ∀ i : Fin 4, flip p i ∈ P) := by
  intro project bank M P largeExposure A occ edges holes U deficit loss
  intro hdis hP hM htotal hmocc hoccupancy hbudget hline hboundary hlargeSubset hstrong hlarge
    hslots hCD hnCD hnDC hbankUnion hsumOcc hdir
  let I := P.filter (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M)
  let total (p : Q 4) := (restrictToFibre U A (lift p)).card
  let opposite (p : Q 4) := parityBank U A (lift p) (!b)
  have hA : A.card = 5 := by simp [A]
  have hout (i : Fin 4) : g i ∉ A := (hcover _).mpr ⟨i, rfl⟩
  have hI : I.card ≤ 1 := at_most_one_pure_interior P M hdis (by omega)
  have hIP : I ⊆ P := filter_subset _ _
  have hAP : largeExposure ⊆ P := hlargeSubset.trans (filter_subset _ _)
  have hAI : Disjoint largeExposure I := disjoint_left.mpr fun p hp hi =>
    (mem_filter.mp hi).2 (mem_filter.mp (hlargeSubset hp)).2
  have hspace : P ∪ M = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hdis, hP, hM]
    decide
  have hneighbour (p : Q 4) (hp : p ∈ I) (i : Fin 4) : flip p i ∈ P := by
    have hu : flip p i ∈ P ∪ M := hspace ▸ mem_univ _
    exact (mem_union.mp hu).resolve_right (fun hi => (mem_filter.mp hp).2 ⟨i, hi⟩)
  have hexposure (p : Q 4) (hp : p ∈ P) (hi : p ∉ I) : ∃ i : Fin 4, flip p i ∈ M := by
    by_contra h
    exact hi (mem_filter.mpr ⟨hp, h⟩)
  have hweighted : 5 * deficit + 21 * largeExposure.card ≤ 63 + 7 * I.card := by
    have h := Q9SevenPureFibreCapacity.mixed_fibre_deficit_with_interior
      P M largeExposure holes edges deficit loss hoccupancy hbudget hline hboundary hlargeSubset hstrong
    change 860 + 5 * deficit + loss + 21 * largeExposure.card ≤
      74 * P.card + 45 * M.card + 7 * I.card at h
    omega
  have hdef : deficit + (∑ p ∈ M, occ p) = 54 := by
    have hs : (∑ p ∈ M, occ p) ≤ 6 * M.card := by
      simpa [Nat.mul_comm] using sum_le_sum hmocc
    change (6 * M.card - (∑ p ∈ M, occ p)) + (∑ p ∈ M, occ p) = 54
    rw [Nat.sub_add_cancel hs, hM]
  have hfibre (p : Q 4) (x : Q 9) : sameFibre A (lift p) x ↔ project x = p := by
    constructor
    · intro h
      exact (funext fun i => h (g i) (hout i)).trans (hproj p)
    · intro h k hk
      obtain ⟨i, rfl⟩ := (hcover k).mp hk
      exact congrFun (h.trans (hproj p).symm) i
  have hmem {S : Finset (Q 9)} {p : Q 4} {x : Q 9} {c : Bool} :
      x ∈ parityBank S A (lift p) c ↔ x ∈ S ∧ parity x = c ∧ project x = p := by
    simp only [mem_parityBank, hfibre]
    tauto
  have hrepr (S : Finset (Q 9)) (p : Q 4) : parityBank S A (lift p) b = bank S p := by
    ext x
    simp only [hmem, bank, mem_filter, and_assoc]
  have hchosenCard (p : Q 4) : (parityBank U A (lift p) b).card = occ p := by
    rw [hrepr, hsumOcc]
  have hsplit (p : Q 4) : total p = occ p + (opposite p).card := by
    have hneg : ((restrictToFibre U A (lift p)).filter (fun x => ¬ parity x = b)) = opposite p := by
      ext x
      simp only [opposite, parityBank, mem_filter]
      cases b <;> cases hx : parity x <;> simp [hx]
    have h := card_filter_add_card_filter_not (s := restrictToFibre U A (lift p)) (fun x => parity x = b)
    rw [hneg] at h
    change (parityBank U A (lift p) b).card + (opposite p).card = total p at h
    rw [hchosenCard] at h
    exact h.symm
  have hfull : 258 = (∑ p ∈ M, total p) + ∑ p ∈ P, total p := by
    have hrestrict (p : Q 4) : restrictToFibre U A (lift p) = U.filter (fun x => project x = p) := by
      ext x
      simp only [restrictToFibre, mem_filter, hfibre]
    calc
      258 = U.card := hsize.symm.trans (card_union_of_disjoint hCD).symm
      _ = ∑ p : Q 4, total p := by
        simp_rw [total, hrestrict]
        exact card_eq_sum_card_fiberwise (f := project) (fun _ _ => mem_univ _)
      _ = _ := by rw [← sum_union hdis.symm, union_comm M P, hspace]
  have hbal : BalancedCriticalSpectrum.IsBalanced U := by
    refine balanced_union hCD (fun x hx y hy hadj => ?_) hc hd
    change hammingDist x y = 1 at hadj
    have h := hsep x hx y hy
    omega
  have hsubcubic (x : Q 9) (hx : x ∈ U) : (directions U x).card ≤ 3 := (hdir x hx).le
  have h17 (p : Q 4) : total p ≤ 17 := by
    have h := _root_.FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen
      U A hA (lift p) b hbal hsubcubic
    change (parityBank U A (lift p) b).card + (opposite p).card ≤ 17 at h
    rwa [hchosenCard, ← hsplit] at h
  have hmix (p : Q 4) (hp : p ∈ M) :
      (occ p = 6 → total p ≤ 15) ∧ (occ p = 5 → total p ≤ 16) := by
    obtain ⟨hpC, hpD⟩ := (mem_filter.mp hp).2
    have hC : (parityBank C A (lift p) b).Nonempty := by rwa [hrepr]
    have hD : (parityBank D A (lift p) b).Nonempty := by rwa [hrepr]
    have h := Q9MixedFibreOccupancy.mixed_five_axis_fibre_occupancy b (lift p) e
      hsep hinside hc hd hregC hregD hC hD
    change ((parityBank C A (lift p) b).card + (parityBank D A (lift p) b).card = 6 →
      total p ≤ 15) ∧ ((parityBank C A (lift p) b).card + (parityBank D A (lift p) b).card = 5 →
      total p ≤ 16) at h
    simpa only [hrepr, occ] using h
  have hfree (S T : Finset (Q 9)) (p : Q 4)
      (hoff : ∀ x : Q 9, ∀ i : Fin 9, x ∈ S → flip x i ∉ T) :
      freeEdges (S ∪ T) (bank S p) A = freeEdges S (bank S p) A := by
    ext v
    simp only [freeEdges, mem_filter, mem_union]
    exact and_congr_right fun hv =>
      or_iff_left (hoff v.1 v.2 (mem_filter.mp (mem_filter.mp (mem_product.mp hv).1).1).1)
  have hfreePure (p : Q 4) (hp : p ∈ P) :
      (freeEdges U (parityBank U A (lift p) b) A).card = edges p := by
    rw [hrepr, hbankUnion]
    change (freeEdges (C ∪ D) (bank C p ∪ bank D p) A).card = edges p
    rcases (mem_filter.mp hp).2 with hC | hD
    · rw [hC.2, union_empty, hfree C D p hnCD]
      simp [edges, freeEdges, hC.2]
    · rw [hD.1, empty_union, union_comm C D, hfree D C p hnDC]
      simp [edges, freeEdges, hD.1]
  have hsat (p : Q 4) (hp : p ∈ P) (ht : total p = 17) :
      occ p ≤ 13 ∧ (p ∉ I → occ p ≤ 12) := by
    have ht' : (parityBank U A (lift p) b).card + (opposite p).card = 17 := by
      rw [hchosenCard, ← hsplit, ht]
    have h := Q9SaturatedPureFibre.chosen_card_le_of_total_seventeen U b (lift p) e hsubcubic ht'
    change (parityBank U A (lift p) b).card ≤ 13 ∧
      ((freeEdges U (parityBank U A (lift p) b) A).card + 6 ≤
        5 * (16 - (parityBank U A (lift p) b).card) → (parityBank U A (lift p) b).card ≤ 12) at h
    rw [hfreePure p hp, hchosenCard p] at h
    exact ⟨h.1, fun hi => h.2 (hboundary p hp (hexposure p hp hi))⟩
  let J (q : Q 4) := occ q + total q
  have hJmixed (q : Q 4) (hq : q ∈ M) : J q ≤ 21 := by
    have ho := hmocc q hq
    have ht := h17 q
    have ⟨h6, h5⟩ := hmix q hq
    change occ q + total q ≤ 21
    by_cases h : occ q = 6
    · have := h6 h
      omega
    by_cases h : occ q = 5
    · have := h5 h
      omega
    omega
  have hJmix : (∑ q ∈ M, J q) ≤ 189 := calc
    _ ≤ ∑ _q ∈ M, (21 : ℕ) := sum_le_sum hJmixed
    _ = _ := by simp [hM]
  have hJpure : 198 ≤ ∑ q ∈ P, J q := by
    simp only [J, sum_add_distrib] at hJmix ⊢
    omega
  have hoccExposed (q : Q 4) (hq : q ∈ P) (hi : q ∉ I) : occ q ≤ 14 := by
    have h := hboundary q hq (hexposure q hq hi)
    change edges q + 6 ≤ 5 * (16 - occ q) at h
    omega
  have hJexposed (q : Q 4) (hq : q ∈ P) (hi : q ∉ I) : J q ≤ 29 := by
    change occ q + total q ≤ 29
    have ht := h17 q
    by_cases h17q : total q = 17
    · have := (hsat q hq h17q).2 hi
      omega
    by_cases h14 : occ q = 14
    · have h := Q9SaturatedPureFibre.three_mul_opposite_card_le_of_chosen_fourteen
        U b (lift q) e ((hchosenCard q).trans h14)
      change 3 * (opposite q).card ≤ (freeEdges U (parityBank U A (lift q) b) A).card at h
      rw [hfreePure q hq] at h
      have hs := hsplit q
      have he := hboundary q hq (hexposure q hq hi)
      change edges q + 6 ≤ 5 * (16 - occ q) at he
      omega
    · have := hoccExposed q hq hi
      omega
  have htransProj (x : Q 9) (i : Fin 4) : project (flip x (g i)) = flip (project x) i := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [project]
    · simp [project, BalancedCriticalSpectrum.flip, hl, g.injective.ne hl]
  have hreprFlip (S : Finset (Q 9)) (p : Q 4) (i : Fin 4) :
      parityBank S A (flip (lift p) (g i)) b = bank S (flip p i) := by
    ext x
    have hp' : project (flip (lift p) (g i)) = flip p i := by
      rw [htransProj]
      exact congrArg (fun q : Q 4 => flip q i) (hproj p)
    have hf : sameFibre A (flip (lift p) (g i)) x ↔ project x = flip p i := by
      constructor
      · intro h
        exact (funext fun t => h (g t) (hout t)).trans hp'
      · intro h k hk
        obtain ⟨t, rfl⟩ := (hcover k).mp hk
        exact congrFun (h.trans hp'.symm) t
    simp only [mem_parityBank, hf, bank, mem_filter, and_assoc]
    tauto
  have hflipNe (q : Q 4) (i : Fin 4) : flip q i ≠ q := by
    intro he
    have hb := congrFun he i
    cases hqi : q i <;> simp [BalancedCriticalSpectrum.flip, hqi] at hb
  have hInterior (c : Q 4) (hcI : c ∈ I) : occ c ≤ 13 := by
    let L := parityBank U A (lift c) b
    let N := (univ : Finset (Fin 4)).image (flip c)
    let R := P \ insert c N
    have hcP := hIP hcI
    have hIeq : ({c} : Finset (Q 4)) = I :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hcI) (by simpa using hI)
    have hN : N ⊆ P := by
      intro q hq
      obtain ⟨i, _, rfl⟩ := mem_image.mp hq
      exact hneighbour c hcI i
    have hcN : c ∉ N := by
      intro hc
      obtain ⟨i, _, he⟩ := mem_image.mp hc
      exact hflipNe c i he
    have hNc : N.card = 4 := by
      rw [card_image_of_injective _ (flip_injective c), card_univ, Fintype.card_fin]
    have hstar : insert c N ⊆ P := insert_subset hcP hN
    have hRc : R.card = 2 := by
      change (P \ insert c N).card = 2
      rw [card_sdiff_of_subset hstar, card_insert_of_notMem hcN, hNc, hP]
    have hJR : (∑ q ∈ R, J q) ≤ 58 := calc
      _ ≤ ∑ _q ∈ R, (29 : ℕ) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hqP,hqstar⟩ := mem_sdiff.mp hq
        refine hJexposed q hqP ?_
        intro hqI
        rw [← hIeq, mem_singleton] at hqI
        exact hqstar (hqI ▸ mem_insert_self _ _)
      _ = _ := by simp [hRc]
    have hsum := sum_sdiff (f := J) hstar
    change (∑ q ∈ R, J q) + (∑ q ∈ insert c N, J q) = _ at hsum
    rw [sum_insert hcN] at hsum
    have hTN : (∑ q ∈ N, total q) ≤ 68 := calc
      _ ≤ ∑ _q ∈ N, (17 : ℕ) := sum_le_sum (fun q _ => h17 q)
      _ = _ := by simp [hNc]
    have hNsplit : (∑ q ∈ N, J q) + (∑ q ∈ N, (opposite q).card) =
        2 * ∑ q ∈ N, total q := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro q _
      have h := hsplit q
      change occ q + total q + (opposite q).card = 2 * total q
      omega
    have hON : (∑ q ∈ N, (opposite q).card) + 4 ≤ J c := by omega
    have haxis (i : Fin 4) :
        (L.filter (fun x => flip x (g i) ∈ U)).card ≤ (opposite (flip c i)).card := by
      have h := Q9TransverseEdgeProfile.transverseEdgeCount_le_target U g b c i
      rw [Q9TransverseEdgeProfile.transverseEdgeCount_eq_card_filter,
        Q9TransverseEdgeProfile.bank_eq_parityBank U g e hcover b c (hproj c),
        Q9TransverseEdgeProfile.bank_eq_parityBank U g e hcover (!b) (flip c i)
          (hproj (flip c i))] at h
      exact h
    have hupper : transverseDegree U L g + 4 ≤ J c := by
      unfold transverseDegree
      have hbound := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => haxis i)
      dsimp only [N] at hON
      rw [sum_image (fun _ _ _ _ he => flip_injective c he)] at hON
      omega
    have hdegree : transverseDegree U L g + (freeEdges U L A).card = 3 * L.card :=
      transverseDegree_add_freeEdges U hdir e g hcover (lift c) b
    change transverseDegree U L g + (freeEdges U (parityBank U A (lift c) b) A).card =
      3 * (parityBank U A (lift c) b).card at hdegree
    rw [hfreePure c hcP, hchosenCard c] at hdegree
    have hfreeOne := hline c hcP
    change edges c ≤ 5 * (16 - occ c) + 1 at hfreeOne
    have hocc := hslots c hcP
    have htotalc := h17 c
    change transverseDegree U L g + 4 ≤ occ c + total c at hupper
    omega
  have hLarge : largeExposure.card ≤ 1 := by
    refine Q9SevenPureSaturation.large_exposure_card_le_one P M I largeExposure occ total deficit
      hP hM hI hIP hAP hAI hneighbour htotal hfull hdef hweighted h17 hmocc
      (fun p hp => (hmix p hp).1) (fun p hp => (hmix p hp).2) hlarge hoccExposed
      (fun p hp => hslots p (hIP hp)) hsat ?_
    intro c hcI h16 _
    have := hInterior c hcI
    omega
  have hMonochromatic (hmono : ∀ q ∈ P, bank D q = ∅) :
      D.card ≤ 66 ∧ (D.card = 66 → ∃ p ∈ P,
        (∀ i : Fin 4, flip p i ∈ P) ∧ HasProfile P (fun q => (bank D q).card) p) := by
    let d (q : Q 4) := (bank D q).card
    let H := M.filter (fun q => 4 ≤ d q)
    let K := M.filter (fun q => d q = 5)
    let E (S : Finset (Q 4)) := P ∩ neighbourhood S
    have hKH : K ⊆ H := by
      intro q hq
      obtain ⟨hqM, hq5⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hqM, by omega⟩
    have hEsub : E K ⊆ E H := by
      intro q hq
      obtain ⟨hqP, hqN⟩ := mem_inter.mp hq
      exact mem_inter.mpr ⟨hqP,
        biUnion_subset_biUnion_of_subset_left closedPattern hKH hqN⟩
    have hnext (S : Finset (Q 4)) (hSM : S ⊆ M) (q : Q 4) (hq : q ∈ E S) :
        ∃ i : Fin 4, flip q i ∈ S := by
      obtain ⟨hqP, hqN⟩ := mem_inter.mp hq
      obtain ⟨p, hp, hqp⟩ := mem_biUnion.mp hqN
      rcases mem_insert.mp (mem_closedPattern_symm hqp) with h | h
      · exact (disjoint_left.mp hdis hqP (h ▸ hSM hp)).elim
      · obtain ⟨i, _, he⟩ := mem_image.mp h
        exact ⟨i, he.symm ▸ hp⟩
    have hElarge : E K ⊆ largeExposure := by
      intro q hq
      have hqP := (mem_inter.mp hq).1
      have hC : (bank C q).Nonempty :=
        ((mem_filter.mp hqP).2.resolve_right (fun h => h.2.ne_empty (hmono q hqP))).1
      obtain ⟨i, hi⟩ := hnext K (filter_subset _ _) q hq
      obtain ⟨hiM, hi5⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hqP, i, hiM, Or.inl ⟨hC, hi5⟩⟩
    have hEK : (E K).card ≤ 1 := (card_le_card hElarge).trans hLarge
    have hHbound (q : Q 4) (hq : q ∈ E H) : J q ≤ 27 := by
      have hqP := (mem_inter.mp hq).1
      obtain ⟨i, hi⟩ := hnext H (filter_subset _ _) q hq
      obtain ⟨hiM, hi4⟩ := mem_filter.mp hi
      have hmixC := ((mem_filter.mp hiM).2).1
      obtain ⟨hmj, hmk⟩ := hmissing (g i) (hout i)
      have hq10 := Q9FourBankShellOrbit.adjacent_fibre_bank_le_ten_of_four_mixed
        b (lift q) e (hout i) hj hk hjk hmj hmk hsep hinside
      change (parityBank C A (flip (lift q) (g i)) b).Nonempty →
        4 ≤ (parityBank D A (flip (lift q) (g i)) b).card →
        (parityBank C A (lift q) b).card ≤ 10 at hq10
      rw [hreprFlip C q i, hreprFlip D q i, hrepr C q] at hq10
      have hq10' := hq10 hmixC hi4
      have ht := h17 q
      change occ q + total q ≤ 27
      simp only [occ, hmono q hqP, card_empty, add_zero]
      omega
    have hKbound (q : Q 4) (hq : q ∈ E K) : J q ≤ 25 := by
      have ho := hlarge q (hElarge hq)
      have ht := h17 q
      change occ q + total q ≤ 25
      omega
    have hcost (q : Q 4) (hq : q ∈ P) :
        J q + (if q ∈ E H then 2 else 0) + (if q ∈ E K then 2 else 0) ≤
          29 + (if q ∈ I then 2 else 0) := by
      by_cases hK : q ∈ E K
      · have hH := hEsub hK
        have h := hKbound q hK
        simp only [hK, hH, if_true]
        omega
      · by_cases hH : q ∈ E H
        · have h := hHbound q hH
          simp only [hK, hH, if_true, if_false]
          omega
        · by_cases hi : q ∈ I
          · have hn := hInterior q hi
            have ht := h17 q
            simp only [hK, hH, hi, if_false, if_true, add_zero]
            change occ q + total q ≤ 31
            by_cases ht17 : total q = 17
            · have := (hsat q hq ht17).1
              omega
            · omega
          · simpa only [hK, hH, hi, if_false, add_zero] using hJexposed q hq hi
    have hcostSum := sum_le_sum hcost
    have hsub (S : Finset (Q 4)) : E S ⊆ P := inter_subset_left
    simp only [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (hsub H),
      inter_eq_right.mpr (hsub K), inter_eq_right.mpr hIP, sum_const, Nat.nsmul_eq_mul, hP]
      at hcostSum
    have hBudget : (E H).card + (E K).card ≤ 3 := by omega
    have hBanks := large_bank_pattern_sum_le hspace hM hKH hEK hBudget
    have hdCap (q : Q 4) (hq : q ∈ M) : d q ≤ 5 := by
      have hpC : 0 < (bank C q).card := card_pos.mpr ((mem_filter.mp hq).2.1)
      have hm := hmocc q hq
      change (bank C q).card + d q ≤ 6 at hm
      omega
    have hdSum : (D.filter (fun x => parity x = b)).card = ∑ q ∈ M, d q := by
      change _ = _
      calc
        _ = ∑ q : Q 4, d q :=
          card_eq_sum_card_fiberwise (f := project) (fun _ _ => mem_univ _)
        _ = (∑ q ∈ P, d q) + ∑ q ∈ M, d q := by rw [← sum_union hdis, hspace]
        _ = _ := by
          have hz : (∑ q ∈ P, d q) = 0 := by
            apply sum_eq_zero
            intro q hq
            simp [d, hmono q hq]
          rw [hz, zero_add]
    have hchosenD := chosen_colour_sum_upper M d hM hdCap
    change (∑ q ∈ M, d q) ≤ 27 + H.card + K.card at hchosenD
    obtain ⟨a, ha⟩ := hDmultiple
    have hDhalf := hDpar
    rw [hdSum] at hDhalf
    refine ⟨by omega, fun h66 => ?_⟩
    have hInt : I.Nonempty := by
      by_contra hnI
      have hzero : I.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hnI)
      have hBudget2 : (E H).card + (E K).card ≤ 2 := by omega
      have hNoInt (q : Q 4) (hq : q ∈ P) : ∃ i : Fin 4, flip q i ∈ M := by
        apply hexposure q hq
        exact fun hqI => hnI ⟨q, hqI⟩
      have hBanks2 := no_interior_large_bank_pattern_sum_le hspace hdis hM hKH hEK hBudget2 hNoInt
      omega
    obtain ⟨p, hp⟩ := hInt
    have hMP : M = univ \ P := by
      ext q
      simp only [mem_sdiff, mem_univ, true_and]
      constructor
      · exact fun hM hP => disjoint_left.mp hdis hP hM
      · intro hn
        exact (mem_union.mp (hspace ▸ mem_univ q)).resolve_left hn
    have hExpose (k : ℕ) :
        exposure flip P d k = E (M.filter (fun q => k ≤ d q)) := by
      ext q
      rw [mem_exposure]
      constructor
      · rintro ⟨hq, r, hr, hk⟩
        obtain ⟨hi, hnP⟩ := mem_sdiff.mp hr
        obtain ⟨i, _, he⟩ := mem_image.mp hi
        exact mem_inter.mpr ⟨hq, mem_biUnion.mpr ⟨r,
          mem_filter.mpr ⟨hMP.symm ▸ mem_sdiff.mpr ⟨mem_univ _, hnP⟩, hk⟩,
          mem_closedPattern_symm (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, he⟩))⟩⟩
      · intro hq
        obtain ⟨i, hi⟩ := hnext _ (filter_subset _ _) q hq
        obtain ⟨hiM, hik⟩ := mem_filter.mp hi
        refine ⟨(mem_inter.mp hq).1, flip q i, mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩, hik⟩
        exact (mem_sdiff.mp (hMP ▸ hiM)).2
    have hK' : M.filter (fun q => 5 ≤ d q) = K := by
      ext q
      simp only [K, mem_filter]
      apply and_congr_right
      intro hq
      have := hdCap q hq
      omega
    have hfreeProj (x : Q 9) (j : Fin 9) (hj : j ∉ univ.map g) : project (flip x j) = project x := by
      funext i
      have hne : g i ≠ j := fun he => hj (mem_map.mpr ⟨i, mem_univ _, he⟩)
      simp [project, BalancedCriticalSpectrum.flip, hne]
    have hRow (q : Q 4) (hq : q ∈ P) :
        (mixedRow flip P q).card ≠ 1 ∧
          ((mixedRow flip P q).card = 2 →
            ∀ s ∈ mixedRow flip P q, ∀ t ∈ mixedRow flip P q, d s = d t) := by
      let R := univ.filter (fun i : Fin 4 => (bank D (BalancedCriticalSpectrum.flip q i)).Nonempty)
      have hRimg : mixedRow flip P q = R.image (flip q) := by
        ext t
        simp only [mixedRow, mem_sdiff, mem_image, R, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, hi⟩, htP⟩
          have htM : t ∈ M := hMP.symm ▸ mem_sdiff.mpr ⟨mem_univ _, htP⟩
          exact ⟨i, hi.symm ▸ (mem_filter.mp htM).2.2, hi⟩
        · rintro ⟨i, hi, he⟩
          refine ⟨⟨i, he⟩, fun htP => ?_⟩
          exact hi.ne_empty (hmono _ (he.symm ▸ htP))
      have hRcard : (mixedRow flip P q).card = R.card := by
        rw [hRimg, card_image_of_injective _ (flip_injective q)]
      obtain ⟨hne1, hPair⟩ :=
        empty_bank_row_coupling (D := D) (b := b) g project htransProj hfreeProj hnoD q (hmono q hq)
      refine ⟨fun hc => hne1 (hRcard.symm.trans hc), ?_⟩
      intro h2 s hs t ht
      rw [hRimg] at hs ht
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
      by_cases hij : i = j
      · rw [hij]
      have hEq : R = {i, j} := by
        symm
        apply eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
        rw [card_pair hij, ← hRcard, h2]
      have hcards := congrArg Finset.card (hPair i j hij hEq)
      have hinv (l : Fin 4) : Function.Injective (fun x : Q 9 => flip x (g l)) :=
        (show Function.Involutive (fun x : Q 9 => flip x (g l)) from
          fun x => BalancedCriticalSpectrum.flip_flip x (g l)).injective
      simpa only [card_image_of_injective _ (hinv i), card_image_of_injective _ (hinv j)] using hcards
    have hAd : Admissible flip P d := by
      refine ⟨?_, ?_, hRow, ?_, ?_⟩
      · rw [← hMP]
        intro q hq
        exact ⟨card_pos.mpr (mem_filter.mp hq).2.2, hdCap q hq⟩
      · rw [← hMP]
        omega
      · rwa [hExpose, hK']
      · rwa [hExpose 4, hExpose 5, hK']
    exact ⟨p, hIP hp, hneighbour p hp,
      transverse_classification P d p hP (hIP hp) (hneighbour p hp) hAd⟩

  have hedge (p : Q 4) (i : Fin 4) (hp : p ∈ P) (hq : flip p i ∈ P)
      (hpC : (bank C p).Nonempty) (hqD : (bank D (flip p i)).Nonempty) : False := by
    have hne : p ≠ flip p i := (hflipNe p i).symm
    let R := P \ ({p, flip p i} : Finset (Q 4))
    have hPair : ({p, flip p i} : Finset (Q 4)) ⊆ P :=
      insert_subset hp (singleton_subset_iff.mpr hq)
    have hRc : R.card = 5 := by
      change (P \ ({p, flip p i} : Finset (Q 4))).card = 5
      rw [card_sdiff_of_subset hPair, card_pair hne, hP]
    have hcap (q : Q 4) (hq : q ∈ P) : J q ≤ 29 + if q ∈ I then 2 else 0 := by
      by_cases hi : q ∈ I
      · simp only [hi, if_true]
        change occ q + total q ≤ 29 + 2
        have hn := hInterior q hi
        have ht := h17 q
        by_cases he : total q = 17
        · have := (hsat q hq he).1
          omega
        · omega
      · simpa [hi] using hJexposed q hq hi
    have hrest : (∑ q ∈ R, J q) ≤ 147 := calc
      _ ≤ ∑ q ∈ R, (29 + if q ∈ I then 2 else 0) :=
        sum_le_sum (fun q hq => hcap q (mem_sdiff.mp hq).1)
      _ = 145 + 2 * (R ∩ I).card := by
        simp [sum_add_distrib, sum_ite_mem, hRc, Nat.mul_comm]
      _ ≤ 147 := by
        have h := (card_le_card (inter_subset_right : R ∩ I ⊆ I)).trans hI
        omega
    obtain ⟨hmj, hmk⟩ := hmissing (g i) (hout i)
    have hpack := (Q9PurePairInvariance.adjacent_fibre_orbit_packing
      b (lift p) e (hout i) hj hk hmj hmk).2.2.2.2
    change (parityBank C A (lift p) b).card +
      (parityBank D A (flip (lift p) (g i)) b).card + _ + _ ≤ 16 at hpack
    rw [hrepr C p, hreprFlip D p i] at hpack
    have hpD := ((mem_filter.mp hp).2).resolve_right (fun h => hpC.ne_empty h.1)
    have hqC := ((mem_filter.mp hq).2).resolve_left (fun h => hqD.ne_empty h.2)
    have hpOcc : occ p = (bank C p).card := by simp [occ, hpD.2]
    have hqOcc : occ (flip p i) = (bank D (flip p i)).card := by simp [occ, hqC.1]
    have hPjoint : J p + J (flip p i) ≤ 50 := by
      change occ p + total p + (occ (flip p i) + total (flip p i)) ≤ 50
      rw [hpOcc, hqOcc]
      have hp17 := h17 p
      have hq17 := h17 (flip p i)
      omega
    have hsum := sum_sdiff (f := J) hPair
    change (∑ q ∈ R, J q) + (∑ q ∈ insert p {flip p i}, J q) = _ at hsum
    rw [sum_insert (by simpa only [mem_singleton] using hne), sum_singleton] at hsum
    omega
  have hMidpoint (q : Q 4) (hq : q ∈ M) (j k : Fin 4)
      (hj : flip q j ∈ P) (hk : flip q k ∈ P)
      (hjC : (bank C (flip q j)).Nonempty) (hkD : (bank D (flip q k)).Nonempty) :
      (∑ p ∈ ({q, flip q j, flip q k} : Finset (Q 4)), J p) ≤ 76 := by
    have hjD := ((mem_filter.mp hj).2).resolve_right (fun h => hjC.ne_empty h.1)
    have hkC := ((mem_filter.mp hk).2).resolve_left (fun h => hkD.ne_empty h.2)
    have hneq : flip q j ≠ flip q k := by
      intro he
      exact hjC.ne_empty (he ▸ hkC.1)
    have hjI : flip q j ∉ I := by
      intro h
      exact (mem_filter.mp h).2 ⟨j, by simpa only [BalancedCriticalSpectrum.flip_flip] using hq⟩
    have hkI : flip q k ∉ I := by
      intro h
      exact (mem_filter.mp h).2 ⟨k, by simpa only [BalancedCriticalSpectrum.flip_flip] using hq⟩
    have hjOcc : occ (flip q j) = (bank C (flip q j)).card := by simp [occ, hjD.2]
    have hkOcc : occ (flip q k) = (bank D (flip q k)).card := by simp [occ, hkC.1]
    have hcap := opposite_midpoint_bank_capacity e b (lift q) (g j) (g k) hsep
    change (parityBank C A (flip (lift q) (g j)) b).card +
        (parityBank D A (flip (lift q) (g k)) b).card + (opposite q).card ≤ 32 at hcap
    rw [hreprFlip, hreprFlip, ← hjOcc, ← hkOcc] at hcap
    have hbranches : occ q ≤ 5 ∨ occ (flip q j) ≤ 8 ∨ occ (flip q k) ≤ 8 := by
      by_cases hq6 : occ q = 6
      · obtain ⟨hqC, hqD⟩ := (mem_filter.mp hq).2
        have hC : (parityBank C A (lift q) b).Nonempty := by rwa [hrepr]
        have hD : (parityBank D A (lift q) b).Nonempty := by rwa [hrepr]
        have hshape := mixed_five_axis_fibre_shape b (lift q) e hsep hinside hC hD
        change (parityBank C A (lift q) b).card ≤ 5 ∧
          (parityBank D A (lift q) b).card ≤ 5 ∧
          (parityBank C A (lift q) b).card + (parityBank D A (lift q) b).card ≤ 6 ∧
          (1 < (parityBank C A (lift q) b).card → (parityBank D A (lift q) b).card ≤ 2) ∧
          (1 < (parityBank D A (lift q) b).card → (parityBank C A (lift q) b).card ≤ 2) at hshape
        rw [hrepr, hrepr] at hshape
        obtain ⟨hC5,hD5,_,hCd,hDc⟩ := hshape
        have hsum : (bank C q).card + (bank D q).card = 6 := hq6
        have hbank5 : (bank C q).card = 5 ∨ (bank D q).card = 5 := by
          by_contra! h
          have hCpos := card_pos.mpr hqC
          have hDpos := card_pos.mpr hqD
          have := hCd (by omega)
          omega
        rcases hbank5 with hC5 | hD5
        · exact Or.inr (Or.inr (hlarge _ (mem_filter.mpr ⟨hk, k, by
            rw [BalancedCriticalSpectrum.flip_flip]
            exact ⟨hq, Or.inr ⟨hkD, hC5⟩⟩⟩)))
        · exact Or.inr (Or.inl (hlarge _ (mem_filter.mpr ⟨hj, j, by
            rw [BalancedCriticalSpectrum.flip_flip]
            exact ⟨hq, Or.inl ⟨hjC, hD5⟩⟩⟩)))
      · have := hmocc q hq
        exact Or.inl (by omega)
    have hJq := hJmixed q hq
    have hJj := hJexposed _ hj hjI
    have hJk := hJexposed _ hk hkI
    have htotalq := hsplit q
    change occ q + total q ≤ 21 at hJq
    have hm : 2 * occ q + (opposite q).card ≤ 21 := by omega
    have h := opposite_midpoint_joint_occupancy (h17 (flip q j)) (h17 (flip q k))
      hJj hJk hm hcap hbranches
    change (∑ p ∈ ({q, flip q j, flip q k} : Finset (Q 4)), J p) ≤ 76
    rw [sum_insert (by
      simp [mem_insert, mem_singleton, (hflipNe q j).symm, (hflipNe q k).symm]),
      sum_insert (by simpa only [mem_singleton] using hneq), sum_singleton]
    change occ q + total q + ((occ (flip q j) + total (flip q j)) +
      (occ (flip q k) + total (flip q k))) ≤ 76
    omega

  have hJT : (∑ u : Q 4, J u) = 387 := by
    have hJP : (∑ u ∈ P, J u) =
        (∑ u ∈ P, occ u) + ∑ u ∈ P, total u := by simp only [J, sum_add_distrib]
    have hJM : (∑ u ∈ M, J u) =
        (∑ u ∈ M, occ u) + ∑ u ∈ M, total u := by simp only [J, sum_add_distrib]
    rw [← hspace, sum_union hdis, hJP, hJM]
    omega
  have hInteriorExcluded (hLeft : ∃ p ∈ P, (bank C p).Nonempty)
      (hRight : ∃ p ∈ P, (bank D p).Nonempty) (z : Q 4) (hz : z ∈ P)
      (hzN : ∀ i : Fin 4, flip z i ∈ P) : False := by
    let S := P.filter fun p => (bank C p).Nonempty
    let T := P.filter fun p => (bank D p).Nonempty
    have hST : S ∪ T = P := by
      ext p
      constructor
      · intro hp
        rcases mem_union.mp hp with hp | hp <;> exact (mem_filter.mp hp).1
      · intro hp
        rcases (mem_filter.mp hp).2 with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨hp, h.1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hp, h.2⟩)
    have hSTdis : Disjoint S T := disjoint_left.mpr fun p hp hq => by
      obtain ⟨hpP, hpC⟩ := mem_filter.mp hp
      have hpD := (mem_filter.mp hq).2
      rcases (mem_filter.mp hpP).2 with h | h
      · exact hpD.ne_empty h.2
      · exact hpC.ne_empty h.1
    have hseven : S.card + T.card = 7 := by
      rw [← card_union_of_disjoint hSTdis, hST, hP]
    have hzI : z ∈ I := by
      refine mem_filter.mpr ⟨hz, ?_⟩
      rintro ⟨i, hi⟩
      exact disjoint_left.mp hdis (hzN i) hi
    have hIz : I = {z} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hzI) (by simpa using hI)).symm
    let cap (p : Q 4) : ℕ := (if p ∈ P then 29 else 21) + if p = z then 1 else 0
    let d (p : Q 4) := cap p - J p
    have hcap (p : Q 4) : J p ≤ cap p := by
      by_cases hpz : p = z
      · subst p
        have h := hInterior z hzI
        have htot := h17 z
        change occ z + total z ≤ _
        simpa [cap, hz] using (show occ z + total z ≤ 30 by omega)
      · by_cases hp : p ∈ P
        · exact (hJexposed p hp (by simpa [hIz] using hpz)).trans (by simp [cap, hp, hpz])
        · have hm := (mem_union.mp (hspace ▸ mem_univ p)).resolve_left hp
          exact (hJmixed p hm).trans (by simp [cap, hp, hpz])
    have hsplitD (p : Q 4) : d p + J p = cap p :=
      Nat.sub_add_cancel (hcap p)
    have hCapTotal : (∑ p : Q 4, cap p) = 393 := by
      have hPconst : (∑ p ∈ P, if p ∈ P then (29 : ℕ) else 21) = 29 * P.card := by
        calc
          _ = ∑ _p ∈ P, (29 : ℕ) := sum_congr rfl (fun p hp => if_pos hp)
          _ = _ := by simp [Nat.mul_comm]
      have hMconst : (∑ p ∈ M, if p ∈ P then (29 : ℕ) else 21) = 21 * M.card := by
        calc
          _ = ∑ _p ∈ M, (21 : ℕ) := sum_congr rfl (fun p hp =>
            if_neg (fun h => disjoint_left.mp hdis h hp))
          _ = _ := by simp [Nat.mul_comm]
      simp only [cap, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      have hsum : (∑ p : Q 4, if p ∈ P then (29 : ℕ) else 21) =
          29 * P.card + 21 * M.card := by rw [← hspace, sum_union hdis, hPconst, hMconst]
      rw [hsum, hP, hM]
    have htotalD : (∑ p : Q 4, d p) = 6 := by
      have hsum : (∑ p : Q 4, d p) + (∑ p : Q 4, J p) = ∑ p : Q 4, cap p := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun p _ => hsplitD p)
      omega
    have hsepST (p : Q 4) (hp : p ∈ S) (i : Fin 4) : flip p i ∉ T := by
      intro hq
      exact hedge p i (mem_filter.mp hp).1 (mem_filter.mp hq).1
        (mem_filter.mp hp).2 (mem_filter.mp hq).2
    have hsepTS (p : Q 4) (hp : p ∈ T) (i : Fin 4) : flip p i ∉ S := by
      intro hq
      exact hsepST _ hq i (by simpa only [BalancedCriticalSpectrum.flip_flip])
    have hpath (m : Q 4) (i j : Fin 4) (hi : flip m i ∈ S) (hj : flip m j ∈ T)
        (hm : m ∉ P) : 3 ≤ d (flip m i) + d m + d (flip m j) := by
      obtain ⟨hiP, hiC⟩ := mem_filter.mp hi
      obtain ⟨hjP, hjD⟩ := mem_filter.mp hj
      have hmM := (mem_union.mp (hspace ▸ mem_univ m)).resolve_left hm
      have hne : flip m i ≠ flip m j := fun he => disjoint_left.mp hSTdis hi (he ▸ hj)
      have hedgeSum := hMidpoint m hmM i j hiP hjP hiC hjD
      rw [sum_insert (by simp [mem_insert, mem_singleton, (hflipNe m i).symm, (hflipNe m j).symm]),
        sum_insert (by simpa only [mem_singleton] using hne), sum_singleton] at hedgeSum
      have hiZ : flip m i ≠ z := by
        intro he
        exact hm (by simpa only [← he, BalancedCriticalSpectrum.flip_flip] using hzN i)
      have hjZ : flip m j ≠ z := by
        intro he
        exact hm (by simpa only [← he, BalancedCriticalSpectrum.flip_flip] using hzN j)
      have hmZ : m ≠ z := fun he => hm (he ▸ hz)
      have hiD := hsplitD (flip m i)
      have hjD' := hsplitD (flip m j)
      have hmD := hsplitD m
      simp [cap, hiP, hjP, hm, hiZ, hjZ, hmZ] at hiD hjD' hmD
      omega
    let receive (i : Fin 4) := Q9TransverseEdgeProfile.transverseEdgeCount U g b z i
    have hcenter : 27 ≤ (∑ i : Fin 4, receive i) + 6 * d z := by
      have he := Q9TransverseEdgeProfile.cubic_bank_incidence_balance U hdir g e hcover b z
      rw [Q9TransverseEdgeProfile.bank_eq_parityBank U g e hcover b z (hproj z),
        Q9TransverseEdgeProfile.bank_eq_parityBank U g e hcover (!b) z (hproj z),
        hchosenCard] at he
      change (∑ i : Fin 4, receive i) + 3 * (opposite z).card =
        _ + 3 * occ z at he
      have ht := h17 z
      have hs := hsplit z
      have hd := hsplitD z
      simp only [cap, if_pos hz, if_pos rfl] at hd
      change d z + (occ z + total z) = 29 + 1 at hd
      omega
    have hleaf (i : Fin 4) : receive i ≤ 2 + 4 * d (flip z i) := by
      let p := flip z i
      change receive i ≤ 2 + 4 * d p
      have hp : p ∈ P := hzN i
      have hpz : p ≠ z := hflipNe z i
      have hd := hsplitD p
      simp only [cap, if_pos hp, if_neg hpz, add_zero] at hd
      have ht := h17 p
      have hs := hsplit p
      have he := Q9TransverseEdgeProfile.transverseEdgeCount_le_target U g b z i
      rw [Q9TransverseEdgeProfile.bank_eq_parityBank U g e hcover (!b) p (hproj p)] at he
      by_cases hzero : d p = 0
      · have hJ : J p = 29 := by
          rw [hzero, zero_add] at hd
          exact hd
        have hrecv := Q9TransverseEdgeProfile.incoming_le_two_of_joint_eq_twenty_nine
          U hdir g e hcover b p i
        dsimp only at hrecv
        rw [Q9TransverseEdgeProfile.bank_eq_parityBank U g e hcover b p (hproj p),
          Q9TransverseEdgeProfile.bank_eq_parityBank U g e hcover (!b) p (hproj p),
          hchosenCard, ← hsplit p] at hrecv
        have htwo : receive i ≤ 2 := by
          simpa only [receive, p, BalancedCriticalSpectrum.flip_flip] using hrecv hJ ht
        exact htwo.trans (by omega)
      · change receive i ≤ (opposite p).card at he
        change d p + (occ p + total p) = 29 at hd
        omega
    obtain ⟨u, hu, huC⟩ := hLeft
    obtain ⟨v, hv, hvD⟩ := hRight
    have hSn : S.Nonempty := ⟨u, mem_filter.mpr ⟨hu, huC⟩⟩
    have hTn : T.Nonempty := ⟨v, mem_filter.mpr ⟨hv, hvD⟩⟩
    rcases (mem_filter.mp hz).2 with hzC | hzD
    · refine Q9InteriorBichromaticOrbits.interior_contradiction S T z
        (mem_filter.mpr ⟨hz,hzC.1⟩) (fun i => ?_) hSTdis hseven hTn hsepST d receive htotalD
        (fun m i j hi hj hm => hpath m i j hi hj (by rwa [hST] at hm)) hcenter hleaf
      rcases (mem_filter.mp (hzN i)).2 with hi | hi
      · exact mem_filter.mpr ⟨hzN i, hi.1⟩
      · exact (hedge z i hz (hzN i) hzC.1 hi.2).elim
    · refine Q9InteriorBichromaticOrbits.interior_contradiction T S z
        (mem_filter.mpr ⟨hz,hzD.2⟩) (fun i => ?_) hSTdis.symm
        ((Nat.add_comm _ _).trans hseven) hSn hsepTS d receive htotalD ?_ hcenter hleaf
      · rcases (mem_filter.mp (hzN i)).2 with hi | hi
        · exact (hedge _ i (hzN i) (by simpa only [BalancedCriticalSpectrum.flip_flip])
            hi.1 (by simpa only [BalancedCriticalSpectrum.flip_flip] using hzD.2)).elim
        · exact mem_filter.mpr ⟨hzN i, hi.2⟩
      · intro m i j hi hj hm
        rw [union_comm, hST] at hm
        have := hpath m j i hj hi hm
        omega

  refine ⟨hLarge, hedge, hMonochromatic, ?_, ?_, hInteriorExcluded⟩
  · intro hexposed
    let S := P.filter fun p => (bank C p).Nonempty
    let T := P.filter fun p => (bank D p).Nonempty
    change S.card ≤ 1 ∨ T.card ≤ 1
    have hST : S ∪ T = P := by
      ext p
      constructor
      · intro hp
        rcases mem_union.mp hp with hp | hp <;> exact (mem_filter.mp hp).1
      · intro hp
        rcases (mem_filter.mp hp).2 with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨hp, h.1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hp, h.2⟩)
    have hSTdis : Disjoint S T := disjoint_left.mpr fun p hp hq => by
      obtain ⟨hpP, hpC⟩ := mem_filter.mp hp
      have hpD := (mem_filter.mp hq).2
      rcases (mem_filter.mp hpP).2 with h | h
      · exact hpD.ne_empty h.2
      · exact hpC.ne_empty h.1
    have hseven : S.card + T.card = 7 := by
      rw [← card_union_of_disjoint hSTdis, hST, hP]
    have hno (p : Q 4) (hp : p ∈ S) (q : Q 4) (hq : q ∈ T) :
        hammingDist p q ≠ 1 := by
      intro he
      obtain ⟨i, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip he
      exact hedge p i (mem_filter.mp hp).1 (mem_filter.mp hq).1
        (mem_filter.mp hp).2 (mem_filter.mp hq).2
    have hstar (p : Q 4) : ¬ closedPattern p ⊆ S ∪ T := by
      rw [hST]
      intro hs
      obtain ⟨i, hi⟩ := hexposed p (hs (mem_insert_self _ _))
      have hiP : flip p i ∈ P := hs (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
      exact disjoint_left.mp hdis hiP hi
    refine FiveCube.small_pure_colour_of_joint_budget S T hSTdis hseven hno hstar J hJT
      ?_ ?_ ?_
    · intro u hu
      rw [hST] at hu
      exact hJexposed u hu (fun hi => (mem_filter.mp hi).2 (hexposed u hu))
    · intro u hu
      rw [hST] at hu
      exact hJmixed u ((mem_union.mp (hspace ▸ mem_univ u)).resolve_left hu)
    · intro a m b' ha hb hm ham hmb
      obtain ⟨haP, haC⟩ := mem_filter.mp ha
      obtain ⟨hbP, hbD⟩ := mem_filter.mp hb
      have hmP : m ∉ P := by simpa only [hST] using hm
      have hmM := (mem_union.mp (hspace ▸ mem_univ m)).resolve_left hmP
      obtain ⟨j, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip
        (show hammingDist m a = 1 by rwa [hammingDist_comm])
      obtain ⟨k, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip hmb
      exact hMidpoint m hmM j k haP hbP haC hbD
  · intro p hp hN
    have hpI : p ∈ I := mem_filter.mpr ⟨hp, by
      rintro ⟨i, hi⟩
      exact disjoint_left.mp hdis (hN i) hi⟩
    have h := hInterior p hpI
    refine ⟨h, ?_⟩
    change occ p + total p ≤ 30
    have ht := h17 p
    omega

end Q9SevenPureSaturationConsumer
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
