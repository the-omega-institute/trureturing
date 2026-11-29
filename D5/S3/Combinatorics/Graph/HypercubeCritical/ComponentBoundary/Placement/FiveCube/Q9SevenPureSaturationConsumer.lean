/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SevenPureSaturationConsumer
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Four transverse flips cannot supply a saturated pure interior with sixteen chosen vertices. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.FiveCubeBalancedFibreCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MixedFibreOccupancy
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SaturatedPureFibre
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SevenPureSaturation
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SevenPureSaturationConsumer

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip flip_flip)
open BalancedCubeComponentBoundary (directions)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (freeEdges restrictToFibre sameFibre)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9FibreTransverseDegree (parityBank transverseDegree transverseDegree_add_freeEdges)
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
/-- In the seven-pure, nine-mixed contact geometry, the total occupancies
and the transverse degree at a full pure interior permit at most one large exposure. -/
theorem seven_pure_large_exposure_card_le_one {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (lift : Q 4 → Q 9) (hproj : ∀ p, (fun i => lift p (g i)) = p)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ V ∈ minimumDisplacements C D b 2, ¬ V ⊆ univ.map e)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hregC : ∀ x ∈ C, (directions C x).card = 3)
    (hregD : ∀ x ∈ D, (directions D x).card = 3)
    (hsize : C.card + D.card = 258) :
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
    largeExposure.card ≤ 1 := by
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
  refine Q9SevenPureSaturation.large_exposure_card_le_one P M I largeExposure occ total deficit
    hP hM hI hIP hAP hAI hneighbour htotal hfull hdef hweighted h17 hmocc
    (fun p hp => (hmix p hp).1) (fun p hp => (hmix p hp).2) hlarge ?_
    (fun p hp => hslots p (hIP hp)) hsat ?_
  · intro p hp hi
    have h := hboundary p hp (hexposure p hp hi)
    change edges p + 6 ≤ 5 * (16 - occ p) at h
    omega
  · intro c hcI hn hneighbours
    let L := parityBank U A (lift c) b
    have hcP := hIP hcI
    have hfreeOne := hline c hcP
    change edges c ≤ 5 * (16 - occ c) + 1 at hfreeOne
    rw [hn] at hfreeOne
    have hdegree : transverseDegree U L g + (freeEdges U L A).card = 3 * L.card :=
      transverseDegree_add_freeEdges U hdir e g hcover (lift c) b
    change transverseDegree U L g + (freeEdges U (parityBank U A (lift c) b) A).card =
      3 * (parityBank U A (lift c) b).card at hdegree
    rw [hfreePure c hcP, hchosenCard c, hn] at hdegree
    have hlower : 47 ≤ transverseDegree U L g := by omega
    have htransProj (x : Q 9) (i : Fin 4) : project (flip x (g i)) = flip (project x) i := by
      funext l
      by_cases hl : l = i
      · subst l
        simp [project]
      · simp [project, BalancedCriticalSpectrum.flip, hl, g.injective.ne hl]
    have haxis (i : Fin 4) :
        (L.filter (fun x => flip x (g i) ∈ U)).card ≤ (opposite (flip c i)).card := by
      apply card_le_card_of_injOn (fun x => flip x (g i))
      · intro x hx
        obtain ⟨hxL, hyU⟩ := mem_filter.mp hx
        have hx' : x ∈ parityBank U A (lift c) b := hxL
        obtain ⟨_, hxb, hxc⟩ := hmem.mp hx'
        change flip x (g i) ∈ parityBank U A (lift (flip c i)) (!b)
        exact hmem.mpr ⟨hyU, by rw [parity_flip, hxb], by rw [htransProj, hxc]⟩
      · intro x _ y _ hxy
        simpa only [BalancedCriticalSpectrum.flip_flip] using congrArg (fun z : Q 9 => BalancedCriticalSpectrum.flip z (g i)) hxy
    have hupper : transverseDegree U L g ≤ 36 := by
      rw [transverseDegree]
      calc
        _ ≤ ∑ _i : Fin 4, (9 : ℕ) := by
          apply sum_le_sum
          intro i _
          obtain ⟨_, hi8, hi17⟩ := hneighbours i
          have hs := hsplit (flip c i)
          exact (haxis i).trans (by omega)
        _ = 36 := by simp
    omega

end Q9SevenPureSaturationConsumer
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
