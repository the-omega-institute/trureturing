/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9FourteenAmbient
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The local two-defect capacities and the transverse joint budget exclude fourteen slots. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FourteenIncidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FourteenBridge
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MixedFibreOccupancy
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9OppositeReceiverCapacity

/-! Incidence transportation for an opposite pure edge in the eight-pure branch. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenAmbient

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced)
local notation "flip" => BalancedCriticalSpectrum.flip
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCubeComponentBoundary (directions)
open Q9FibreTransverseDegree (parityBank)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9InactiveContactFibre (mixed_five_axis_fibre_capacity)
open Q9EightPureOppositeEdges (interiors)
open Q9TransverseEdgeProfile (bank mem_bank bank_eq_parityBank transverseEdgeCount
  transverseEdgeCount_le_source transverseEdgeCount_le_target transverseEdgeCount_eq_card_filter)
open Q9FourteenIncidence (no_large_side_fourteen no_empty_side_fourteen)
open private pure_pair_joint_lower_bound from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureFibreBudget
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private projected_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter

set_option maxHeartbeats 5000000 in
open Classical in
/-- In the eight-pure branch, the ambient incidence budget excludes
fourteen chosen slots on an opposite pure edge. -/
theorem no_fourteen {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hbU : IsBalanced (C ∪ D))
    (hC : ∀ x ∈ C, (directions C x).card = 3)
    (hD : ∀ x ∈ D, (directions D x).card = 3)
    (hdU : ∀ x ∈ C ∪ D, (directions (C ∪ D) x).card = 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (P : Finset (Q 4)) (hP : P.card = 8) (colour : Q 4 → Bool)
    (hpure : ∀ p ∈ P, if colour p then bank C g b p = ∅ else bank D g b p = ∅)
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty) :
    let U := C ∪ D
    let n := fun p => (bank U g b p).card
    let m := fun p => (bank U g (!b) p).card
    let J := fun p => 2 * n p + m p
    (∑ p, J p) = 387 →
    (∀ p ∉ P, J p ≤ 21) →
    (∀ p ∈ P, p ∉ interiors P → J p ≤ 29) →
    (∀ p ∈ interiors P, J p ≤ 30) →
    (∀ p, n p + m p ≤ 17) →
    ∀ {p q : Q 4}, p ∈ P → q ∈ P → (hypercube 4).Adj p q →
      colour p ≠ colour q → n p + n q = 14 → False := by
  intro U n m J hTotal hMixedJ hExposed hInterior h17
  let A := univ.map e
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) : 2 ≤ hammingDist x y := by
    rw [hammingDist_comm]
    exact hsep y hy x hx
  have hCD : Disjoint C D := disjoint_left.mpr fun x hxc hxd => by
    have h := hsep x hxc x hxd
    simp at h
  have hNoFlip (S T : Finset (Q 9))
      (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y) (x : Q 9) (i : Fin 9)
      (hx : x ∈ S) : flip x i ∉ T := by
    intro hy
    have h := hST x hx _ hy
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hBU (p : Q 4) : bank U g b p = bank C g b p ∪ bank D g b p := by
    ext x
    simp only [mem_bank, U, mem_union]
    constructor
    · rintro ⟨hC | hD, hpar, hproj⟩
      · exact Or.inl ⟨hC, hpar, hproj⟩
      · exact Or.inr ⟨hD, hpar, hproj⟩
    · rintro (⟨hC, hpar, hproj⟩ | ⟨hD, hpar, hproj⟩)
      · exact ⟨Or.inl hC, hpar, hproj⟩
      · exact ⟨Or.inr hD, hpar, hproj⟩
  have hpC (p : Q 4) (hp : p ∈ P) (h : colour p = false) : bank U g b p = bank C g b p := by
    rw [hBU, show bank D g b p = ∅ by simpa [h] using hpure p hp, union_empty]
  have hpD (p : Q 4) (hp : p ∈ P) (h : colour p = true) : bank U g b p = bank D g b p := by
    rw [hBU, show bank C g b p = ∅ by simpa [h] using hpure p hp, empty_union]
  have hUnionTransverse {S : Finset (Q 9)} {p : Q 4}
      (hs : bank U g b p = bank S g b p)
      (hno : ∀ x ∈ bank S g b p, ∀ a : Fin 4, flip x (g a) ∈ U → flip x (g a) ∈ S)
      (a : Fin 4) (hS : S ⊆ U) :
      transverseEdgeCount U g b p a = transverseEdgeCount S g b p a := by
    simp only [transverseEdgeCount_eq_card_filter, hs]
    congr 1
    ext x
    simp only [mem_filter]
    exact and_congr_right fun hx => ⟨hno x hx a, fun h => hS h⟩
  have hTransC (p : Q 4) (hp : p ∈ P) (hc : colour p = false) (a : Fin 4) :
      transverseEdgeCount U g b p a = transverseEdgeCount C g b p a :=
    hUnionTransverse (hpC p hp hc) (fun x hx a h =>
      (or_iff_left (hNoFlip C D hsep x (g a) (mem_bank.mp hx).1)).mp (mem_union.mp h))
      a subset_union_left
  have hTransD (p : Q 4) (hp : p ∈ P) (hd : colour p = true) (a : Fin 4) :
      transverseEdgeCount U g b p a = transverseEdgeCount D g b p a :=
    hUnionTransverse (hpD p hp hd) (fun x hx a h =>
      (or_iff_right (hNoFlip D C hsep' x (g a) (mem_bank.mp hx).1)).mp (mem_union.mp h))
      a subset_union_right
  have hmixedN (p : Q 4) (hp : p ∉ P) : n p ≤ 6 := by
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    obtain ⟨hleft, hright⟩ := hmixed p hp
    have hDisj : Disjoint (bank C g b p) (bank D g b p) :=
      disjoint_left.mpr fun x hx hy => disjoint_left.mp hCD (mem_bank.mp hx).1 (mem_bank.mp hy).1
    change (bank U g b p).card ≤ 6
    rw [hBU, card_union_of_disjoint hDisj]
    rw [bank_eq_parityBank C g e hcover b p hz] at hleft ⊢
    rw [bank_eq_parityBank D g e hcover b p hz] at hright ⊢
    exact mixed_five_axis_fibre_capacity b z e hsep hinside hleft hright
  have hmixedOpp (p : Q 4) (hp : p ∉ P) :
      (bank C g (!b) p).card ≤ 9 ∧ (bank D g (!b) p).card ≤ 9 := by
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    obtain ⟨hleft, hright⟩ := hmixed p hp
    have hins : ∀ T ∈ minimumDisplacements D C b 2, ¬ T ⊆ A := by
      intro T hT
      rw [minimumDisplacements_swap_two D C b] at hT
      exact hinside T hT
    rw [bank_eq_parityBank C g e hcover b p hz] at hleft
    rw [bank_eq_parityBank D g e hcover b p hz] at hright
    rw [bank_eq_parityBank C g e hcover (!b) p hz, bank_eq_parityBank D g e hcover (!b) p hz]
    exact ⟨Q9MixedFibreOccupancy.mixed_opposite_card_le_nine b z e hsep' hins
        (fun v hv => (hC v hv).le) hright hleft,
      Q9MixedFibreOccupancy.mixed_opposite_card_le_nine b z e hsep hinside
        (fun v hv => (hD v hv).le) hleft hright⟩
  have hNoZeroFourteen {p q : Q 4} (hp : p ∈ P) (hq : q ∈ P)
      (hadj : (hypercube 4).Adj p q) (hlarge : n p = 14) (hzero : n q = 0) :
      False := by
    obtain ⟨i, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip hadj
    let q := flip p i
    change n q = 0 at hzero
    let T := fun a => transverseEdgeCount U g b p a
    let R := fun a => transverseEdgeCount U g (!b) q a
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    have hs : (parityBank U A z b).card = 14 := by
      change (parityBank U (univ.map e) z b).card = 14
      rw [← bank_eq_parityBank U g e hcover b p hz]
      exact hlarge
    have hm2 : m p ≤ 2 := by
      change (bank U g (!b) p).card ≤ 2
      rw [bank_eq_parityBank U g e hcover (!b) p hz]
      exact Q9TwoHoleBank.opposite_card_le_two U b z e (fun x hx => (hdU x hx).le) hs
    have hzq : flip z (g i) ∘ g = q := by
      change z ∘ g = p at hz
      rw [projected_flip, hz]
    have hm16 : m q ≤ 16 := by
      change (bank U g (!b) q).card ≤ 16
      rw [bank_eq_parityBank U g e hcover (!b) q hzq]
      refine (card_le_card ?_).trans (five_axis_parity_fibre_card e (flip z (g i)) (!b)).le
      intro x hx
      obtain ⟨_, hf, hb⟩ := mem_parityBank.mp hx
      exact mem_parityBank.mpr ⟨mem_univ _, hf, hb⟩
    have hTD := Q9TransverseEdgeProfile.cubic_bank_incidence_balance U hdU g e hcover b p
    have hRD := Q9TransverseEdgeProfile.cubic_bank_incidence_balance U hdU g e hcover (!b) q
    change (∑ a, T a) + 3 * m p = _ + 3 * n p at hTD
    simp only [Bool.not_not] at hRD
    change (∑ a, R a) + 3 * n q = _ + 3 * m q at hRD
    have ht (a : Fin 4) : T a ≤ m (flip p a) := transverseEdgeCount_le_target U g b p a
    have hTi : T i ≤ 14 := (transverseEdgeCount_le_source U g b p i).trans hlarge.le
    have hrTarget (a : Fin 4) : R a ≤ n (flip q a) := by
      simpa only [R, n, Bool.not_not] using transverseEdgeCount_le_target U g (!b) q a
    have hRi : R i ≤ 14 := by
      have h := hrTarget i
      rw [show flip q i = p from BalancedCriticalSpectrum.flip_flip _ _, hlarge] at h
      exact h
    have hMixT (a : Fin 4) (ha : flip p a ∉ P) : T a ≤ 9 := by
      change transverseEdgeCount U g b p a ≤ 9
      cases h : colour p
      · rw [hTransC p hp h a]
        exact (transverseEdgeCount_le_target C g b p a).trans (hmixedOpp _ ha).1
      · rw [hTransD p hp h a]
        exact (transverseEdgeCount_le_target D g b p a).trans (hmixedOpp _ ha).2
    exact no_empty_side_fourteen P hP n m hTotal hMixedJ hExposed hInterior h17 i hp hq hlarge
      hzero hm2 hm16 T R (by omega)
      (by change 3 * m q ≤ ∑ a, R a; omega) ht hTi hRi
      (transverseEdgeCount_le_source U g (!b) q) hMixT
      (fun a ha => (hrTarget a).trans (hmixedN _ ha))
      (fun a ha => Q9FourteenSquareCapacity.transverse_edge_add_banks_le_thirty_two
        U hbU g e hcover b p i a ha.symm)
  have hClassifier {p q : Q 4} (hp : p ∈ P) (hq : q ∈ P)
      (hadj : (hypercube 4).Adj p q) (hcolour : colour p ≠ colour q)
      (h14 : n p + n q = 14) (hpPos : 0 < n p) (hqPos : 0 < n q) :
      12 ≤ max (n p) (n q) ∧ m p + m q ≤ 16 := by
    have hlow := pure_pair_joint_lower_bound P hP J hTotal hMixedJ hExposed hInterior hp hq hadj.ne
    change 43 ≤ (2 * n p + m p) + (2 * n q + m q) at hlow
    have hOpp : 15 ≤ m p + m q := by omega
    obtain ⟨i, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip hadj
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    have hz' : flip z (g i) ∘ g = flip p i := by
      change z ∘ g = p at hz
      rw [projected_flip, hz]
    have hi := (hcover (g i)).mpr ⟨i, rfl⟩
    have hParity (X Y : Finset (Q 9))
        (hsepXY : ∀ x ∈ X, ∀ y ∈ Y, 2 ≤ hammingDist x y)
        (hunion : X ∪ Y = U)
        (hleft : bank U g b p = bank X g b p)
        (hright : bank U g b (flip p i) = bank Y g b (flip p i))
        (hmiss : ({g i, j} : Finset (Fin 9)) ∉ minimumDisplacements X Y b 2 ∧
          ({g i, k} : Finset (Fin 9)) ∉ minimumDisplacements X Y b 2) :
        12 ≤ max (n p) (n (flip p i)) ∧ m p + m (flip p i) ≤ 16 := by
      have hdegXY : ∀ u ∈ X ∪ Y, (directions (X ∪ Y) u).card ≤ 3 := by
        rw [hunion]
        exact fun u hu => (hdU u hu).le
      have hbalXY : IsBalanced (X ∪ Y) := hunion ▸ hbU
      have hsepGraph (x : Q 9) (hx : x ∈ X) (y : Q 9) (hy : y ∈ Y) :
          ¬ (hypercube 9).Adj x y := by
        intro ha
        have hh := hsepXY x hx y hy
        change hammingDist x y = 1 at ha
        omega
      have hr := Q9FourteenBridge.fourteen_slot_occupancy b z e hi hj hk hjk
        hmiss.1 hmiss.2 hsepGraph hdegXY hbalXY
      rw [← bank_eq_parityBank X g e hcover b p hz,
        ← bank_eq_parityBank Y g e hcover b (flip p i) hz',
        ← bank_eq_parityBank (X ∪ Y) g e hcover (!b) p hz,
        ← bank_eq_parityBank (X ∪ Y) g e hcover (!b) (flip p i) hz',
        hunion, ← hleft, ← hright] at hr
      exact hr h14 hpPos hqPos (h17 _) (h17 _) hOpp
    have hmiss' : ({g i, j} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 ∧
        ({g i, k} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
      rw [minimumDisplacements_swap_two D C b]
      exact hmissing _ hi
    cases hp' : colour p <;> cases hq' : colour (flip p i)
    · exact (hcolour (hp'.trans hq'.symm)).elim
    · exact hParity C D hsep rfl (hpC _ hp hp') (hpD _ hq hq') (hmissing _ hi)
    · exact hParity D C hsep' (union_comm _ _) (hpD _ hp hp') (hpC _ hq hq') hmiss'
    · exact (hcolour (hp'.trans hq'.symm)).elim
  have hLarge {p q : Q 4} (hp : p ∈ P) (hq : q ∈ P)
      (hadj : (hypercube 4).Adj p q) (hcolour : colour p ≠ colour q)
      (h14 : n p + n q = 14) (hlarge : 12 ≤ n p) (hqPos : 0 < n q)
      (hOpp : m p + m q ≤ 16) : False := by
    have hSmall : (bank C g (!b) q).card ≤ 11 ∧ (bank D g (!b) q).card ≤ 11 := by
      obtain ⟨i, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip hadj
      cases hp' : colour p <;> cases hq' : colour (flip p i)
      · exact (hcolour (hp'.trans hq'.symm)).elim
      · have hL := Q9OppositeReceiverCapacity.transverse_disjoint_capacity C D g e hcover b p i hsep
        rw [← hpC _ hp hp'] at hL
        change n p + (bank D g (!b) (flip p i)).card ≤ 16 at hL
        have hR : (bank D g b (flip p i)).Nonempty := by
          rw [← hpD _ hq hq']; exact card_pos.mp hqPos
        exact ⟨Q9OppositeReceiverCapacity.free_star_opposite_capacity D C g e hcover b _ hR hsep',
          by omega⟩
      · have hL := Q9OppositeReceiverCapacity.transverse_disjoint_capacity D C g e hcover b p i hsep'
        rw [← hpD _ hp hp'] at hL
        change n p + (bank C g (!b) (flip p i)).card ≤ 16 at hL
        have hR : (bank C g b (flip p i)).Nonempty := by
          rw [← hpC _ hq hq']; exact card_pos.mp hqPos
        exact ⟨by omega,
          Q9OppositeReceiverCapacity.free_star_opposite_capacity C D g e hcover b _ hR hsep⟩
      · exact (hcolour (hp'.trans hq'.symm)).elim
    let T := transverseEdgeCount U g b
    have hDemand (r : Q 4) : 3 * n r ≤ (∑ a, T r a) + 3 * m r := by
      have h := Q9TransverseEdgeProfile.cubic_bank_incidence_balance U hdU g e hcover b r
      change (∑ a, T r a) + 3 * m r = _ + 3 * n r at h
      omega
    have hCap (r : Q 4) (a : Fin 4) : T r a ≤ m (flip r a) :=
      transverseEdgeCount_le_target U g b r a
    have hSmallCap (r : Q 4) (a : Fin 4) (hrq : flip r a = q) : T r a ≤ 11 := by
      by_cases hr : r ∈ P
      · change transverseEdgeCount U g b r a ≤ 11
        cases hc : colour r
        · rw [hTransC r hr hc a]
          exact (transverseEdgeCount_le_target C g b r a).trans (hrq ▸ hSmall.1)
        · rw [hTransD r hr hc a]
          exact (transverseEdgeCount_le_target D g b r a).trans (hrq ▸ hSmall.2)
      · exact (transverseEdgeCount_le_source U g b r a).trans ((hmixedN r hr).trans (by decide))
    exact no_large_side_fourteen P hP n m hTotal hMixedJ hExposed hInterior h17
      hp hq hadj.symm hadj.ne h14 hlarge hOpp T (fun r _ => hDemand r) hCap hSmallCap
  intro p q hp hq hadj hc h14
  by_cases hp0 : n p = 0
  · exact hNoZeroFourteen hq hp hadj.symm (by omega) hp0
  by_cases hq0 : n q = 0
  · exact hNoZeroFourteen hp hq hadj (by omega) hq0
  obtain ⟨hlarge, hOpp⟩ := hClassifier hp hq hadj hc h14 (by omega) (by omega)
  by_cases hl : 12 ≤ n p
  · exact hLarge hp hq hadj hc h14 hl (by omega) hOpp
  · exact hLarge hq hp hadj.symm hc.symm (by omega) (by omega) (by omega) (by omega)

#print axioms no_fourteen

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenAmbient
