/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightPureRows
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transverse transport and mixed receiver inequalities for eight pure fibres. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SeparatedParityBanks
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9GeometricNumericalBridge
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9OppositeReceiverCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MixedFibreOccupancy

/-! Incidence bounds for the disconnected eight-pure contact configuration. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DisconnectedEightPureRows

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced)
open BalancedCubeComponentBoundary (directions mem_directions)
open Q9FibreTransverseDegree (parityBank)
open Q9InactiveContactFibre (freeEdges)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9TransverseEdgeProfile
open Q9SevenPureNumericalProfile
open Q9GeometricNumericalBridge (counts pureMasks)
open Q9PureFibreEdgeCapacity (adjacent_fibre_five_point_capacity)

open private component from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9GeometricNumericalData
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private projected_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private five_axis_cross_distance from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private free_penalty_of_opposite_neighbour from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

local notation "flip" => BalancedCriticalSpectrum.flip
private abbrev CoversComplement (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9) : Prop :=
  ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j

private abbrev Separated (C D : Finset (Q 9)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y

private abbrev Cubic (S : Finset (Q 9)) : Prop :=
  ∀ x ∈ S, (directions S x).card = 3

private abbrev NoInternalContact (C D : Finset (Q 9)) (b : Bool) (e : Fin 5 ↪ Fin 9) : Prop :=
  ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e

private abbrev TwoMissingAxes (C D : Finset (Q 9)) (b : Bool) (e : Fin 5 ↪ Fin 9)
    (j k : Fin 9) : Prop :=
  ∀ i ∉ univ.map e, ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
    ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2

variable {C D : Finset (Q 9)} {b : Bool} {e : Fin 5 ↪ Fin 9} {g : Fin 4 ↪ Fin 9}

private theorem separated_swap (hsep : Separated C D) : Separated D C := by
  intro x hx y hy
  rw [hammingDist_comm]
  exact hsep y hy x hx

private theorem pure_banks {c : Bool} {p : Mask} (hp : p ∈ pureMasks C D b g c) :
    (bank (component C D c) g b (cubeMask p)).Nonempty ∧
      bank (component C D (!c)) g b (cubeMask p) = ∅ := by
  simpa only [pureMasks, mem_filter, mem_univ, true_and] using hp

/-- Each opposite vertex of a mixed five-point chosen bank has two free neighbours. -/
theorem mixed_five_free_eq (hcover : CoversComplement e g) (hsep : Separated C D)
    (hinside : NoInternalContact C D b e) (hC : Cubic C) (hD : Cubic D)
    (c : Bool) (p : Mask)
    (hother : (bank (component C D (!c)) g b (cubeMask p)).Nonempty)
    (hfive : (counts C D b e g).chosen c p = 5) :
    (counts C D b e g).free c p = 2 * (counts C D b e g).opposite c p := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) (cubeMask p)
  have shell {S T : Finset (Q 9)} (hsep : Separated T S)
      (hinside : NoInternalContact T S b e) (hS : Cubic S)
      (ht : (bank T g b (cubeMask p)).Nonempty) (hs : (bank S g b (cubeMask p)).card = 5) :
      (freeEdges S (bank S g b (cubeMask p)) (univ.map e)).card =
        2 * (bank S g (!b) (cubeMask p)).card := by
    rw [bank_eq_parityBank T g e hcover b _ hz] at ht
    rw [bank_eq_parityBank S g e hcover b _ hz] at hs ⊢
    rw [bank_eq_parityBank S g e hcover (!b) _ hz]
    obtain ⟨x, hx⟩ := ht
    obtain ⟨hxT, hxF, hxb⟩ := mem_parityBank.mp hx
    have h := Q9MixedOppositeBankLift.mixed_opposite_bank_lift b z e hx hsep
      (fun y hy => (hS y hy).le) (by omega : 4 ≤ (parityBank S (univ.map e) z b).card)
      (fun y hy => by
        obtain ⟨hyS, hyF, hyb⟩ := mem_parityBank.mp hy
        exact five_axis_cross_distance b z (univ.map e) (by simp) hsep hinside
          hxT hyS hxb hyb hxF hyF)
    exact (h.2.2.2 hs).1
  cases c
  · exact shell (S := C) (T := D) (separated_swap hsep)
      (by simpa only [NoInternalContact, minimumDisplacements_swap_two D C b] using hinside) hC hother hfive
  · exact shell hsep hinside hD hother hfive

open private one_four_opposite_card_bounds from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MixedFibreOccupancy
open private full_minority_card_le_three from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixPureEndpointSupply
open private opposite_edge_chosen_le_sixteen from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

open Classical in
/-- The number of foreign opposite vertices falls with the size of the chosen
bank. The last drop uses the four/five near-antipodes around a foreign point. -/
private theorem mixed_receiver_count {S T : Finset (Q 9)}
    (hcover : CoversComplement e g) (hsep : Separated S T)
    (hinside : NoInternalContact S T b e) (hS : Cubic S) (hT : Cubic T)
    (p : Mask) (hPS : (bank S g b (cubeMask p)).Nonempty)
    (hPT : (bank T g b (cubeMask p)).Nonempty) :
    let n := (bank S g b (cubeMask p)).card
    let m := (bank T g (!b) (cubeMask p)).card
    m ≤ 9 ∧ (2 ≤ n → m ≤ 8) ∧ (3 ≤ n → m ≤ 7) ∧
      (4 ≤ n → n ≤ 5 → m ≤ 3) := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) (cubeMask p)
  have hs := bank_eq_parityBank S g e hcover b (cubeMask p) hz
  have ht := bank_eq_parityBank T g e hcover b (cubeMask p) hz
  have ho := bank_eq_parityBank T g e hcover (!b) (cubeMask p) hz
  have h9 := Q9MixedFibreOccupancy.mixed_opposite_card_le_nine b z e hsep hinside
    (fun y hy => (hT y hy).le) (hs ▸ hPS) (ht ▸ hPT)
  obtain ⟨h8, h7⟩ := Q9OppositeReceiverCapacity.free_stars_opposite_capacity
    S T g e hcover b (cubeMask p) hsep
  refine ⟨ho.symm ▸ h9, h8, h7, ?_⟩
  intro hlo hhi
  change 4 ≤ (bank S g b (cubeMask p)).card at hlo
  change (bank S g b (cubeMask p)).card ≤ 5 at hhi
  change (bank T g (!b) (cubeMask p)).card ≤ 3
  rw [hs] at hlo hhi
  rw [ho]
  obtain ⟨x, hx⟩ := ht ▸ hPT
  have hcross (y : Q 9) (hy : y ∈ parityBank S (univ.map e) z b) :
      hammingDist x y = 4 := by
    obtain ⟨hxT, hxF, hxb⟩ := mem_parityBank.mp hx
    obtain ⟨hyS, hyF, hyb⟩ := mem_parityBank.mp hy
    rw [hammingDist_comm]
    exact five_axis_cross_distance b z (univ.map e) (by simp) hsep hinside
      hyS hxT hyb hxb hyF hxF
  by_cases hfour : (parityBank S (univ.map e) z b).card = 4
  · exact (one_four_opposite_card_bounds b z e hx hfour hcross
      (separated_swap hsep) hS hT).1
  · exact full_minority_card_le_three b z e hx (by omega) hcross (separated_swap hsep) hT

open Classical in
/-- Both ways to transport a chosen bank to a transverse neighbour bound
the opposing bank there. The bound applies before choosing a layout. -/
theorem transverse_cross_colour_caps (hcover : CoversComplement e g)
    (hsep : Separated C D)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e)
    (hmissing : TwoMissingAxes C D b e j k) (c : Bool) (p : Mask) (i : Fin 4) :
    let K := counts C D b e g
    K.chosen c p + K.chosen (!c) (maskFlip p i) ≤ 16 ∧
    K.chosen c p + K.opposite (!c) (maskFlip p i) ≤ 16 := by
  intro K
  have hswap : TwoMissingAxes D C b e j k := by
    intro l hl
    rw [minimumDisplacements_swap_two D C b]
    exact hmissing l hl
  cases c
  · change (bank C g b (cubeMask p)).card + (bank D g b (cubeMask (maskFlip p i))).card ≤ 16 ∧
      (bank C g b (cubeMask p)).card + (bank D g (!b) (cubeMask (maskFlip p i))).card ≤ 16
    rw [decode_flip]
    exact ⟨opposite_edge_chosen_le_sixteen b g e hcover hj hk hmissing (cubeMask p) i,
      Q9OppositeReceiverCapacity.transverse_disjoint_capacity C D g e hcover b (cubeMask p) i hsep⟩
  · change (bank D g b (cubeMask p)).card + (bank C g b (cubeMask (maskFlip p i))).card ≤ 16 ∧
      (bank D g b (cubeMask p)).card + (bank C g (!b) (cubeMask (maskFlip p i))).card ≤ 16
    rw [decode_flip]
    exact ⟨opposite_edge_chosen_le_sixteen b g e hcover hj hk hswap (cubeMask p) i,
      Q9OppositeReceiverCapacity.transverse_disjoint_capacity D C g e hcover b (cubeMask p) i
        (separated_swap hsep)⟩

open Classical in
/-- Exact receiver capacity according to the chosen bank size in a mixed fibre. -/
theorem mixed_receiver_caps (hcover : CoversComplement e g) (hsep : Separated C D)
    (hinside : NoInternalContact C D b e) (hC : Cubic C) (hD : Cubic D)
    (c : Bool) (p : Mask) (hpC : (bank C g b (cubeMask p)).Nonempty)
    (hpD : (bank D g b (cubeMask p)).Nonempty) :
    let K := counts C D b e g
    let n := K.chosen c p
    let m := K.opposite (!c) p
    m ≤ 9 ∧ (2 ≤ n → m ≤ 8) ∧ (3 ≤ n → m ≤ 7) ∧
      (4 ≤ n → n ≤ 5 → m ≤ 3) := by
  cases c
  · exact mixed_receiver_count hcover hsep hinside hC hD p hpC hpD
  · have hins : NoInternalContact D C b e := by
      intro T h
      rw [minimumDisplacements_swap_two D C b] at h
      exact hinside T h
    exact mixed_receiver_count hcover (separated_swap hsep) hins hD hC p hpD hpC

open Classical in
/-- A pure bank adjacent to a mixed one loses six free incidences. If its
opposite bank contains the other colour, those vertices cost one extra unit
each in the joint count. -/
theorem exposed_free_and_foreign_caps (hcover : CoversComplement e g) (hsep : Separated C D)
    (hC : Cubic C) (hD : Cubic D) (hc : IsBalanced C) (hd : IsBalanced D)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : TwoMissingAxes C D b e j k)
    (c : Bool) (p : Mask) (hp : p ∈ pureMasks C D b g c) (i : Fin 4)
    (hother : (bank (component C D (!c)) g b (cubeMask (maskFlip p i))).Nonempty)
    (htotal : (counts C D b e g).total p ≤ 17)
    (hjoint : (counts C D b e g).joint p ≤ 29) :
    let K := counts C D b e g
    K.free c p + 5 * K.chosen c p ≤ 74 ∧
      2 * K.chosen c p + K.opposite c p + 2 * K.opposite (!c) p ≤ 29 := by
  intro K
  have hrow {S T : Finset (Q 9)} (hST : Separated S T) (hT : Cubic T)
      (hbal : IsBalanced T) (hmiss : TwoMissingAxes S T b e j k)
      (hforeign : (bank S g b (cubeMask (maskFlip p i))).Nonempty)
      (hresident : (bank T g b (cubeMask p)).Nonempty)
      (hcard : (bank T g b (cubeMask p)).card + (bank T g (!b) (cubeMask p)).card +
        (bank S g (!b) (cubeMask p)).card ≤ 17)
      (hJ : 2 * (bank T g b (cubeMask p)).card + (bank T g (!b) (cubeMask p)).card +
        (bank S g (!b) (cubeMask p)).card ≤ 29) :
      (freeEdges T (bank T g b (cubeMask p)) (univ.map e)).card +
          5 * (bank T g b (cubeMask p)).card ≤ 74 ∧
      2 * (bank T g b (cubeMask p)).card + (bank T g (!b) (cubeMask p)).card +
          2 * (bank S g (!b) (cubeMask p)).card ≤ 29 := by
    rw [decode_flip] at hforeign
    have hf := free_penalty_of_opposite_neighbour b g e hcover hST hbal
      (fun x hx => (hT x hx).le) hj hk hjk hmiss (cubeMask p) i hforeign
    have hf' : (freeEdges T (bank T g b (cubeMask p)) (univ.map e)).card +
        5 * (bank T g b (cubeMask p)).card ≤ 74 := by omega
    exact ⟨hf', Q9SeparatedParityBanks.exposed_joint_add_foreign_le_twenty_nine b g e (cubeMask p)
      hcover (separated_swap hST) hresident hcard hJ⟩
  have hswap : TwoMissingAxes D C b e j k := by
    intro l hl
    rw [minimumDisplacements_swap_two D C b]
    exact hmissing l hl
  obtain ⟨hp', hzero⟩ := pure_banks hp
  cases c
  · change bank D g b (cubeMask p) = ∅ at hzero
    simp [Counts.joint, Counts.total, Counts.totalChosen, Counts.totalOpposite, counts,
      component, hzero] at htotal hjoint
    exact hrow (S := D) (T := C) (separated_swap hsep) hC hc hswap hother hp'
      (by omega) (by omega)
  · change bank C g b (cubeMask p) = ∅ at hzero
    simp [Counts.joint, Counts.total, Counts.totalChosen, Counts.totalOpposite, counts,
      component, hzero] at htotal hjoint
    exact hrow (S := C) (T := D) hsep hD hd hmissing hother hp' (by omega) (by omega)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DisconnectedEightPureRows
