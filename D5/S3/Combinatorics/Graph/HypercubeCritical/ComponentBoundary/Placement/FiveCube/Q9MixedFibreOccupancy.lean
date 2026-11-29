/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9MixedFibreOccupancy
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Full and singly deficient mixed five-axis fibres have at most fifteen and sixteen vertices. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneFourMixedSlack
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixPureEndpointSupply

/-! Local occupancy in mixed five-axis fibres with five or six chosen vertices. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9MixedFibreOccupancy

open Finset
open BalancedCriticalSpectrum (Q flip)
open BalancedCubeComponentBoundary (directions mem_directions)
open CubicContactDistance (hamming_flip_of_ne)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (sameFibre restrictToFibre freeEdges)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9FibreTransverseDegree (parityBank)
open Q9MixedOppositeBank (Q5 neighborCount)
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private five_axis_cross_distance mixed_five_axis_fibre_shape
  freeEdges_le_of_five_near_antipodes from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private full_minority_card_le_three from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixPureEndpointSupply
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private even_diff_of_parity_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.HuangUnitSupportGap

/-- Specialize the free-five-cube count to the parity banks in the contact fibre. -/
private theorem one_four_opposite_card_bounds {S T : Finset (Q 9)}
    (b : Bool) (z : Q 9) (e : Fin 5 ↪ Fin 9) {x : Q 9}
    (hx : x ∈ parityBank T (univ.map e) z b)
    (hfour : (parityBank S (univ.map e) z b).card = 4)
    (hcross : ∀ y ∈ parityBank S (univ.map e) z b, hammingDist x y = 4)
    (hsep : ∀ u ∈ T, ∀ v ∈ S, 2 ≤ hammingDist u v)
    (hregS : ∀ y ∈ S, (directions S y).card = 3)
    (hregT : ∀ y ∈ T, (directions T y).card = 3) :
    (parityBank T (univ.map e) z (!b)).card ≤ 3 ∧
      (parityBank S (univ.map e) z (!b)).card ≤ 8 := by
  classical
  let A := univ.map e
  let project (u : Q 9) : Q5 := u ∘ e
  let P (U : Finset (Q 9)) (c : Bool) := (parityBank U A z c).image project
  obtain ⟨_, hxF, hxb⟩ := mem_parityBank.mp hx
  have hdist {u v : Q 9} (hu : sameFibre A z u) (hv : sameFibre A z v) :
      hammingDist (project u) (project v) = hammingDist u v := by
    unfold hammingDist
    apply card_bij (fun i _ => e i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · intro i _ j _ hij
      exact e.injective hij
    · intro j hj
      have hd := (mem_filter.mp hj).2
      have hjA : j ∈ A := by
        by_contra hn
        exact hd ((hu j hn).trans (hv j hn).symm)
      obtain ⟨i, _, rfl⟩ := mem_map.mp hjA
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hd⟩, rfl⟩
  have hcard (U : Finset (Q 9)) (c : Bool) :
      (P U c).card = (parityBank U A z c).card := by
    apply card_image_of_injOn
    intro u hu v hv he
    apply hammingDist_eq_zero.mp
    rw [← hdist (mem_parityBank.mp hu).2.1 (mem_parityBank.mp hv).2.1, he, hammingDist_self]
  have hsepP {c d : Bool} {u v : Q5} (hu : u ∈ P T c) (hv : v ∈ P S d) :
      2 ≤ hammingDist u v := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨hyT, hyF, _⟩ := mem_parityBank.mp hy
    obtain ⟨hwS, hwF, _⟩ := mem_parityBank.mp hw
    rw [hdist hyF hwF]
    exact hsep y hyT w hwS
  have hodd {U : Finset (Q 9)} {r : Q5} (hr : r ∈ P U (!b)) :
      Odd (hammingDist (project x) r) := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hr
    obtain ⟨_, hyF, hyb⟩ := mem_parityBank.mp hy
    rw [hdist hxF hyF, hammingDist_comm x y]
    have hne : y ≠ x := by
      intro he
      rw [he, hxb] at hyb
      cases b <;> contradiction
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have heven : Even (hammingDist (flip y j) x) := by
      apply even_diff_of_parity_eq
      change parity (flip y j) = parity x
      rw [parity_flip, hyb, Bool.not_not, hxb]
    rw [← hamming_flip_of_ne hj]
    exact heven.add_odd odd_one
  have hdegree (U : Finset (Q 9)) (hreg : ∀ y ∈ U, (directions U y).card = 3)
      (c : Bool) : ∀ u ∈ P U c, neighborCount (P U (!c)) u ≤ 3 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    obtain ⟨huU, huF, _⟩ := mem_parityBank.mp hu
    unfold neighborCount
    calc
      _ ≤ ((directions U u).image (fun j => project (flip u j))).card := by
        apply card_le_card
        intro w hw
        obtain ⟨hwP, hw1⟩ := mem_filter.mp hw
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hwP
        obtain ⟨hyU, hyF, _⟩ := mem_parityBank.mp hy
        have hadj := (hdist huF hyF).symm.trans hw1
        have hne : u ≠ y := hammingDist_ne_zero.mp (by rw [hadj]; decide)
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
        have hflip := hamming_flip_of_ne hj
        have he : flip u j = y := hammingDist_eq_zero.mp (by omega)
        exact mem_image.mpr ⟨j, (mem_directions U u j).mpr (he.symm ▸ hyU),
          congrArg project he⟩
      _ ≤ 3 := card_image_le.trans (hreg u huU).le
  have hxP : project x ∈ P T b := mem_image_of_mem _ hx
  have hdistFour : ∀ y ∈ P S b, hammingDist (project x) y = 4 := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact (hdist hxF (mem_parityBank.mp hv).2.1).trans (hcross v hv)
  have hsepBanks : ∀ u ∈ insert (project x) (P T (!b)), ∀ v ∈ P S b ∪ P S (!b),
      2 ≤ hammingDist u v := by
    intro u hu v hv
    rcases mem_insert.mp hu with rfl | hu
    · rcases mem_union.mp hv with hv | hv <;> exact hsepP hxP hv
    · rcases mem_union.mp hv with hv | hv <;> exact hsepP hu hv
  have h := _root_.Q9OneFourMixedSlack.one_four_mixed_slack_bounds (project x)
    (P S b) (P T (!b)) (P S (!b)) ((hcard S b).trans hfour) hdistFour
    (fun _ hr => (mem_union.mp hr).elim (fun ht => hodd ht) (fun hs => hodd hs))
    hsepBanks (hdegree T hregT b _ hxP) (hdegree S hregS b)
    (by simpa only [Bool.not_not] using hdegree S hregS (!b))
  simpa only [hcard] using h.2.2

private theorem opposite_card_bounds {S T : Finset (Q 9)}
    (b : Bool) (z : Q 9) (e : Fin 5 ↪ Fin 9)
    (hT : (parityBank T (univ.map e) z b).Nonempty)
    (hcross : ∀ x ∈ parityBank T (univ.map e) z b,
      ∀ y ∈ parityBank S (univ.map e) z b, hammingDist x y = 4)
    (hsep : ∀ u ∈ T, ∀ v ∈ S, 2 ≤ hammingDist u v)
    (hbal : BalancedCriticalSpectrum.IsBalanced S)
    (hregS : ∀ y ∈ S, (directions S y).card = 3)
    (hregT : ∀ y ∈ T, (directions T y).card = 3) :
    let chosen := parityBank S (univ.map e) z b
    let opposite := (parityBank T (univ.map e) z (!b)).card +
      (parityBank S (univ.map e) z (!b)).card
    (chosen.card = 5 → opposite ≤ 9) ∧ (chosen.card = 4 → opposite ≤ 11) := by
  intro chosen opposite
  obtain ⟨x, hx⟩ := hT
  constructor
  · intro hfive
    have h12 := freeEdges_le_of_five_near_antipodes (univ.map e) (by simp) x z
      (mem_parityBank.mp hx).2.1 hfive (fun y hy => (mem_parityBank.mp hy).1)
      (fun y hy => ⟨(mem_parityBank.mp hy).2.1, hcross x hx y hy⟩)
      (fun y hy => (hregS y hy).le) hbal
    have hshell := Q9MixedOppositeBankLift.mixed_opposite_bank_lift b z e hx hsep
      (fun y hy => (hregS y hy).le) (show 4 ≤ chosen.card by omega) (hcross x hx)
    have hedge := (hshell.2.2.2 hfive).1
    change (freeEdges S chosen (univ.map e)).card = 2 * (parityBank S (univ.map e) z (!b)).card at hedge
    change (freeEdges S chosen (univ.map e)).card ≤ 12 at h12
    have hthree := full_minority_card_le_three b z e hx hfive (hcross x hx) hsep hregT
    dsimp only [opposite]
    omega
  · intro hfour
    obtain ⟨hthree, height⟩ :=
      one_four_opposite_card_bounds b z e hx hfour (hcross x hx) hsep hregS hregT
    dsimp only [opposite]
    omega

set_option maxHeartbeats 1000000 in
/-- In a mixed five-axis contact fibre, chosen occupancy six forces total occupancy
at most fifteen, and chosen occupancy five forces total occupancy at most sixteen. -/
theorem mixed_five_axis_fibre_occupancy {C D : Finset (Q 9)}
    (b : Bool) (z : Q 9) (e : Fin 5 ↪ Fin 9)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ V ∈ minimumDisplacements C D b 2, ¬ V ⊆ univ.map e)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hregC : ∀ x ∈ C, (directions C x).card = 3)
    (hregD : ∀ y ∈ D, (directions D y).card = 3) :
    let A := univ.map e
    let B (S : Finset (Q 9)) (c : Bool) := parityBank S A z c
    let n := (B C b).card + (B D b).card
    let total := (restrictToFibre (C ∪ D) A z).card
    (B C b).Nonempty → (B D b).Nonempty →
      (n = 6 → total ≤ 15) ∧ (n = 5 → total ≤ 16) := by
  classical
  intro A B n total hC hD
  have hcross : ∀ x ∈ B C b, ∀ y ∈ B D b, hammingDist x y = 4 := by
    intro x hx y hy
    obtain ⟨hxC, hxF, hxb⟩ := mem_parityBank.mp hx
    obtain ⟨hyD, hyF, hyb⟩ := mem_parityBank.mp hy
    exact five_axis_cross_distance b z A (by simp [A]) hsep hinside
      hxC hyD hxb hyb hxF hyF
  have hCfirst := opposite_card_bounds b z e hC hcross hsep hd hregD hregC
  have hDfirst := opposite_card_bounds b z e hD
    (fun y hy x hx => (hammingDist_comm y x).trans (hcross x hx y hy))
    (fun y hy x hx => by
      rw [hammingDist_comm]
      exact hsep x hx y hy) hc hregC hregD
  have hshape := mixed_five_axis_fibre_shape b z e hsep hinside hC hD
  have hCD : 1 < (B C b).card → (B D b).card ≤ 2 := hshape.2.2.2.1
  have hDC : 1 < (B D b).card → (B C b).card ≤ 2 := hshape.2.2.2.2
  have hsingleton (hn : 5 ≤ n) : (B C b).card = 1 ∨ (B D b).card = 1 := by
    have hCpos := card_pos.mpr hC
    have hDpos := card_pos.mpr hD
    dsimp only [n] at hn
    by_cases hC1 : (B C b).card = 1
    · exact Or.inl hC1
    · right
      have hDle := hCD (by omega)
      by_contra hD1
      have hCle := hDC (by omega)
      omega
  have hpartition (S : Finset (Q 9)) :
      (restrictToFibre S A z).card = (B S b).card + (B S (!b)).card := by
    have hneg : (restrictToFibre S A z).filter (fun y => ¬ parity y = b) = B S (!b) := by
      ext y
      simp only [B, parityBank, mem_filter]
      cases b <;> cases hy : parity y <;> simp [hy]
    have h := card_filter_add_card_filter_not (s := restrictToFibre S A z)
      (fun y => parity y = b)
    rw [hneg] at h
    exact h.symm
  have hunion : restrictToFibre (C ∪ D) A z = restrictToFibre C A z ∪ restrictToFibre D A z := by
    ext y
    simp only [restrictToFibre, mem_filter, mem_union, or_and_right]
  have hdis : Disjoint (restrictToFibre C A z) (restrictToFibre D A z) := by
    apply disjoint_left.mpr
    intro y hyC hyD
    have h := hsep y (mem_filter.mp hyC).1 y (mem_filter.mp hyD).1
    simp at h
  have htotal : total = n + ((B C (!b)).card + (B D (!b)).card) := by
    dsimp only [total, n]
    rw [hunion, card_union_of_disjoint hdis, hpartition C, hpartition D]
    omega
  constructor
  · intro hn
    have hchosen : (B C b).card + (B D b).card = 6 := hn
    rcases hsingleton (by omega) with hC1 | hD1
    · have h := hCfirst.1 (show (B D b).card = 5 by omega)
      change (B C (!b)).card + (B D (!b)).card ≤ 9 at h
      omega
    · have h := hDfirst.1 (show (B C b).card = 5 by omega)
      change (B D (!b)).card + (B C (!b)).card ≤ 9 at h
      omega
  · intro hn
    have hchosen : (B C b).card + (B D b).card = 5 := hn
    rcases hsingleton (by omega) with hC1 | hD1
    · have h := hCfirst.2 (show (B D b).card = 4 by omega)
      change (B C (!b)).card + (B D (!b)).card ≤ 11 at h
      omega
    · have h := hDfirst.2 (show (B C b).card = 4 by omega)
      change (B D (!b)).card + (B C (!b)).card ≤ 11 at h
      omega

end Q9MixedFibreOccupancy
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
