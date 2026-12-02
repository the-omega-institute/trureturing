/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9SevenPureEndpointSupply
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Actual endpoint incidences exclude the one-empty branch with seven pure fibres. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixPureEndpointSupply
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureEmptyExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SmallMixedSupply

/-! The seven-pure exclusion with the actual transported incidences. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SevenPureEndpointSupply

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open BalancedCubeComponentBoundary (directions)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (freeEdges)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9FibreTransverseDegree (parityBank)
open Q9PureBankIncidences (incoming)

open Classical in
/-- Seven pure chosen banks force nine mixed banks. The signed five-cube
occupation bound controls pure supply, and the Q4 exclusion uses the actual
opposite endpoints of the given cubic components. -/
theorem nine_mixed_of_seven_pure {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (lift : Q 4 → Q 9) (hproj : ∀ p, (fun i => lift p (g i)) = p)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ V ∈ minimumDisplacements C D b 2, ¬ V ⊆ univ.map e)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hregC : ∀ x ∈ C, (directions C x).card = 3)
    (hregD : ∀ x ∈ D, (directions D x).card = 3) :
    let project (x : Q 9) : Q 4 := fun i => x (g i)
    let bank (S : Finset (Q 9)) (p : Q 4) :=
      (S.filter (fun x => parity x = b)).filter (fun x => project x = p)
    let M := univ.filter (fun p => (bank C p).Nonempty ∧ (bank D p).Nonempty)
    let P := univ.filter (fun p => ((bank C p).Nonempty ∧ bank D p = ∅) ∨
      (bank C p = ∅ ∧ (bank D p).Nonempty))
    let largeExposure := P.filter (fun p => ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M ∧
      (((bank C p).Nonempty ∧ (bank D (BalancedCriticalSpectrum.flip p i)).card = 5) ∨
        ((bank D p).Nonempty ∧ (bank C (BalancedCriticalSpectrum.flip p i)).card = 5)))
    let A := univ.map e
    let occ (p : Q 4) := (bank C p).card + (bank D p).card
    let edges (p : Q 4) := (freeEdges C (bank C p) A).card + (freeEdges D (bank D p) A).card
    let holes (p : Q 4) := 16 - occ p
    let U := C ∪ D
    let deficit := 6 * M.card - ∑ p ∈ M, occ p
    let loss := 15 * M.card - ∑ p ∈ M, edges p
    Disjoint P M →
    P.card = 7 →
    129 = (∑ p ∈ M, occ p) + (∑ p ∈ P, occ p) →
    (∀ p ∈ M, occ p ≤ 6) →
    129 + deficit + (∑ p ∈ P, holes p) ≤ 6 * M.card + 16 * P.card →
    215 + loss ≤ 15 * M.card + ∑ p ∈ P, edges p →
    (∀ p ∈ P, edges p ≤ 5 * holes p + 1) →
    (∀ p ∈ P, (∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M) →
      edges p + 6 ≤ 5 * holes p) →
    (∀ p ∈ largeExposure, edges p + 27 ≤ 5 * holes p) →
    M.card = 9 := by
  intro project bank M P largeExposure A occ edges holes U deficit loss
  intro hdis hP htotal hoccCap hoccupancy hbudget hline hboundary hstrong
  let L := (U.filter (fun x => parity x = b)).filter (fun x => project x ∈ P)
  let supply (p : Q 4) := ∑ y ∈ parityBank U A (lift p) (!b), incoming L y
  have hdeficit : (∑ p ∈ M, (6 - occ p)) = deficit := by
    rw [sum_tsub_distrib _ hoccCap]
    simp [deficit, Nat.mul_comm]
  have hA : largeExposure ⊆ P.filter (fun p => ∃ i : Fin 4,
      BalancedCriticalSpectrum.flip p i ∈ M) := by
    intro p hp
    obtain ⟨hpP, i, hi, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpP, i, hi⟩
  have hweighted := Q9SevenPureFibreCapacity.seven_pure_fibre_capacity P M largeExposure
    holes edges hP hdis deficit loss hoccupancy hbudget hline hboundary hA hstrong
  obtain ⟨hdemand, hpure, hmixed, hempty, _, _⟩ :=
    Q9SixPureEndpointSupply.incoming_bounds b e g hcover lift hproj hsep hinside hc hd
      hregC hregD deficit hdis hdeficit hoccCap
      (fun z => Q9SmallMixedSupply.small_mixed_transverseDegree_le e g hcover z b
        hsep hinside hregC hregD)
  have hmixedOccLe : (∑ p ∈ M, occ p) ≤ 6 * M.card := by
    calc
      _ ≤ ∑ _p ∈ M, (6 : ℕ) := sum_le_sum hoccCap
      _ = _ := by simp [Nat.mul_comm]
  have hmixedOcc := Nat.sub_add_cancel hmixedOccLe
  change deficit + (∑ p ∈ M, occ p) = 6 * M.card at hmixedOcc
  refine Q9SevenPureEmptyExclusion.nine_mixed_of_seven_pure P M supply deficit loss
    largeExposure.card hP hdis hweighted.1 ?_ ?_ ?_ ?_ ?_
  · intro h8
    obtain ⟨hi, hw, _, _⟩ := hweighted.2.2.1 h8
    exact ⟨hi, hw⟩
  · intro h8
    change 3 * (∑ p ∈ P, occ p) = ∑ p : Q 4, supply p at hdemand
    rw [h8] at hmixedOcc
    omega
  · intro h8
    have hsum : (∑ p ∈ P, supply p) ≤ 3 * ((∑ p ∈ P, holes p) + 7) := by
      calc
        _ ≤ ∑ p ∈ P, 3 * (holes p + 1) :=
          sum_le_sum hpure
        _ = _ := by
          rw [← mul_sum, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Nat.mul_one, hP]
    rw [h8, hP] at hoccupancy
    omega
  · intro h8
    change (∑ p ∈ M, supply p) ≤ 6 * M.card + 12 * deficit + 12 * largeExposure.card
      at hmixed
    rwa [h8] at hmixed
  · intro z hz
    exact hempty z (by rw [hz]; exact mem_singleton_self z)

end Q9SevenPureEndpointSupply
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
