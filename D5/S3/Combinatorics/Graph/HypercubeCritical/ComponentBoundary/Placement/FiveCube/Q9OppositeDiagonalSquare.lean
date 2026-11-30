/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9OppositeDiagonalSquare
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The joint occupancy bound on opposite-colour diagonals excludes a partition into four transverse squares. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9OppositePureTwoStep
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9UniqueEdgeSupplies
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9OppositeReceiverCapacity

/-! A linear occupancy bound on a transverse square with an opposite-colour pure diagonal. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges

open Finset
open scoped BigOperators

/-- A square with opposite-colour pure corners and mixed midpoints has joint
occupancy at most 96. The five-point midpoint case uses both colour bounds. -/
private theorem square_joint_le_ninety_six (a b c d e f g h : ℕ)
    (ha : a + e ≤ 17) (hb : b + f ≤ 17)
    (hap : 2 * a + e ≤ 29) (hbp : 2 * b + f ≤ 29)
    (hcm : 2 * c + g ≤ 21) (hdm : 2 * d + h ≤ 21)
    (hcd : c ≤ 6 ∧ d ≤ 6)
    (hcg : a + b + g ≤ 32) (hdh : a + b + h ≤ 32)
    (hexposed : c = 6 ∨ d = 6 → a ≤ 8 ∨ b ≤ 8)
    (hfive : 9 ≤ a → 9 ≤ b → c = 5 → g ≤ 10) :
    (2 * a + e) + (2 * b + f) + (2 * c + g) + (2 * d + h) ≤ 96 := by
  by_cases hlarge : c = 6 ∨ d = 6
  · rcases hexposed hlarge with hsmall | hsmall <;> omega
  · by_cases hsum : a + b = 21
    · by_cases ha' : 9 ≤ a
      · by_cases hb' : 9 ≤ b
        · by_cases hfive' : c = 5
          · have := hfive ha' hb' hfive'
            omega
          · omega
        · omega
      · omega
    · by_cases hlow : a + b ≤ 20 <;> omega

open BalancedCriticalSpectrum (Q IsBalanced)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (freeEdges mixed_five_axis_fibre_capacity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TransverseEdgeProfile (bank mem_bank bank_eq_parityBank)
open Q9UniqueEdgeSupplies (opposing_neighbour_le_eight five_one_of_chosen_six)
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram
open private parity_filter_card free_penalty_of_opposite_neighbour
  mixed_bank_joint_le_twenty_one joint_le_twenty_nine_of_free_penalty from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

open Q9FibreTransverseDegree (parityBank)
open private one_four_opposite_card_bounds from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MixedFibreOccupancy
open private five_axis_cross_distance mixed_five_axis_fibre_shape from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private projected_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates

set_option maxHeartbeats 1000000 in
open Classical in
/-- A partition into four transverse squares with opposite-colour pure diagonals
cannot support the balanced 258-point configuration. Slots 0 and 1 are the
pure corners and slots 2 and 3 are the two mixed corners. -/
theorem no_opposite_diagonal_square_partition {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hjA : j ∈ univ.map e) (hkA : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (P : Finset (Q 4)) (colour : Q 4 → Bool)
    (hpure : ∀ p ∈ P, if colour p then bank C g b p = ∅ else bank D g b p = ∅)
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty)
    (hsize : C.card + D.card = 258)

    (square : Fin 4 × Fin 4 ≃ Q 4)
    (hleft : ∀ k, square (k, 0) ∈ P ∧ colour (square (k, 0)) = false)
    (hright : ∀ k, square (k, 1) ∈ P ∧ colour (square (k, 1)) = true)
    (hmid : ∀ k (r : Fin 4), 2 ≤ r.val → square (k, r) ∉ P ∧
      ∃ i j : Fin 4, flip (square (k, r)) i = square (k, 0) ∧
        flip (square (k, r)) j = square (k, 1)) : False := by
  have hC := fun x hx => regular_directions C hrC (x := x) hx
  have hD := fun x hx => regular_directions D hrD (x := x) hx
  let U := C ∪ D
  let A := univ.map e
  let n (p : Q 4) := (bank U g b p).card
  let m (p : Q 4) := (bank U g (!b) p).card
  let J (p : Q 4) := 2 * n p + m p
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) : 2 ≤ hammingDist x y := by
    rw [hammingDist_comm]
    exact hsep y hy x hx
  have hmissing' (i : Fin 9) (hi : i ∉ A) :
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
    rw [minimumDisplacements_swap_two D C b]
    exact hmissing i hi
  have hNoFlip (S T : Finset (Q 9))
      (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y) (x : Q 9) (i : Fin 9)
      (hx : x ∈ S) : BalancedCriticalSpectrum.flip x i ∉ T := by
    intro hy
    have h := hST x hx _ hy
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hdU (x : Q 9) (hx : x ∈ U) : (directions U x).card = 3 := by
    rcases mem_union.mp hx with h | h
    · have he : directions U x = directions C x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_left (hNoFlip C D hsep x i h)
      rw [he, hC x h]
    · have he : directions U x = directions D x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_right (hNoFlip D C hsep' x i h)
      rw [he, hD x h]
  have hCD : Disjoint C D := disjoint_left.mpr fun x hxc hxd => by
    have h := hsep x hxc x hxd
    simp at h
  have hSum (t : Bool) : (∑ p : Q 4, (bank U g t p).card) = 129 := by
    have hbank : (U.filter fun x => parity x = t).card =
        ∑ p : Q 4, (bank U g t p).card :=
      card_eq_sum_card_fiberwise (f := fun x : Q 9 => x ∘ g)
        (s := U.filter fun x => parity x = t) (t := (univ : Finset (Q 4)))
        (fun _ _ => mem_univ _)
    rw [← hbank]
    have ha := parity_filter_card C t hrC
    have hb := parity_filter_card D t hrD
    have hdis : Disjoint (C.filter fun x => parity x = t) (D.filter fun x => parity x = t) :=
      disjoint_left.mpr fun x hx hy =>
        disjoint_left.mp hCD (mem_filter.mp hx).1 (mem_filter.mp hy).1
    change ((C ∪ D).filter fun x => parity x = t).card = 129
    rw [filter_union, card_union_of_disjoint hdis]
    omega
  have hbU : IsBalanced U := balanced_union hCD (fun x hxc y hyd h => by
    change hammingDist x y = 1 at h
    have := hsep x hxc y hyd
    omega) hc hd
  have h17 (p : Q 4) : n p + m p ≤ 17 := by
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    simp only [n, m, bank_eq_parityBank U g e hcover _ p hz]
    exact _root_.FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen
      U A (by simp [A]) z b hbU (fun x hx => (hdU x hx).le)
  have hMixedJ (p : Q 4) (hp : p ∉ P) : J p ≤ 21 :=
    mixed_bank_joint_le_twenty_one b g e hcover hsep hinside hc hd hC hD p
      (hmixed p hp).1 (hmixed p hp).2 (h17 p)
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
  have hFreeC (p : Q 4) : freeEdges U (bank C g b p) A = freeEdges C (bank C g b p) A := by
    ext v
    simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union, U]
    exact and_congr_right fun hv => or_iff_left (hNoFlip C D hsep _ _ (mem_bank.mp hv.1).1)
  have hFreeD (p : Q 4) : freeEdges U (bank D g b p) A = freeEdges D (bank D g b p) A := by
    ext v
    simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union, U]
    exact and_congr_right fun hv => or_iff_right (hNoFlip D C hsep' _ _ (mem_bank.mp hv.1).1)
  have hExposed (p : Q 4) (hp : p ∈ P) (hi : p ∉ interiors P) : J p ≤ 29 := by
    have h : ¬ ∀ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ P :=
      fun h => hi (mem_filter.mpr ⟨hp, h⟩)
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    have hbound : (freeEdges U (bank U g b p) A).card + 6 ≤ 5 * (16 - n p) := by
      unfold n
      cases hpC' : colour p
      · rw [hpC p hp hpC', hFreeC]
        exact free_penalty_of_opposite_neighbour b g e hcover hsep' hc
          (fun x hx => (hC x hx).le) hjA hkA hjk hmissing' p i (hmixed _ hi).2
      · rw [hpD p hp hpC', hFreeD]
        exact free_penalty_of_opposite_neighbour b g e hcover hsep hd
          (fun x hx => (hD x hx).le) hjA hkA hjk hmissing p i (hmixed _ hi).1
    rw [show n p = (bank U g b p).card from rfl, bank_eq_parityBank U g e hcover b p hz] at hbound
    have hJ := joint_le_twenty_nine_of_free_penalty U e z b hbU
      (fun x hx => (hdU x hx).le) hbound
    simpa only [J, n, m, bank_eq_parityBank U g e hcover _ p hz] using hJ
  have hscore (k : Fin 4) : (∑ r : Fin 4, J (square (k, r))) ≤ 96 := by
    let a := square (k, 0)
    let d := square (k, 1)
    let q := square (k, 2)
    let r := square (k, 3)
    have haP : a ∈ P := (hleft k).1
    have hdP : d ∈ P := (hright k).1
    have haC : bank U g b a = bank C g b a := hpC a haP (hleft k).2
    have hdD : bank U g b d = bank D g b d := hpD d hdP (hright k).2
    obtain ⟨hqP, i, j, hi, hj⟩ := hmid k 2 (by decide)
    obtain ⟨hrP, l, s, hl, hs⟩ := hmid k 3 (by decide)
    change flip q i = a at hi
    change flip q j = d at hj
    change flip r l = a at hl
    change flip r s = d at hs
    have hExpo (p x : Q 4) (hp : p ∈ P) (hx : x ∉ P)
        (i : Fin 4) (he : flip x i = p) : J p ≤ 29 := by
      apply hExposed p hp
      intro hpI
      have h' : flip p i = x := by rw [← he, BalancedCriticalSpectrum.flip_flip]
      exact hx (h' ▸ (mem_filter.mp hpI).2 i)
    have hJa := hExpo a q haP hqP i hi
    have hJd := hExpo d q hdP hqP j hj
    have hLocal (x : Q 4) (hx : x ∉ P) (i j : Fin 4)
        (hi : flip x i = a) (hj : flip x j = d) :
        n x ≤ 6 ∧ n a + n d + m x ≤ 32 ∧ (n x = 6 → n a ≤ 8 ∨ n d ≤ 8) := by
      obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) x
      change z ∘ g = x at hz
      have hzA : flip z (g i) ∘ g = a := (projected_flip g z i).trans
        ((congrArg (fun p : Q 4 => flip p i) hz).trans hi)
      have hzD : flip z (g j) ∘ g = d := (projected_flip g z j).trans
        ((congrArg (fun p : Q 4 => flip p j) hz).trans hj)
      have hmidCap := opposite_midpoint_bank_capacity e b z (g i) (g j) hsep
      have h32 : n a + n d + m x ≤ 32 := by
        change (parityBank C A (flip z (g i)) b).card +
          (parityBank D A (flip z (g j)) b).card + (parityBank U A z (!b)).card ≤ 32 at hmidCap
        simpa only [n, m, haC, hdD, A, bank_eq_parityBank C g e hcover b a hzA,
          bank_eq_parityBank D g e hcover b d hzD, bank_eq_parityBank U g e hcover (!b) x hz]
          using hmidCap
      have hBankCard : n x = (bank C g b x).card + (bank D g b x).card := by
        rw [show n x = (bank U g b x).card from rfl, hBU, card_union_of_disjoint]
        exact disjoint_left.mpr fun t ht hu => disjoint_left.mp hCD
          (mem_bank.mp ht).1 (mem_bank.mp hu).1
      obtain ⟨hCx, hDx⟩ := hmixed x hx
      have hCz := (bank_eq_parityBank C g e hcover b x hz) ▸ hCx
      have hDz := (bank_eq_parityBank D g e hcover b x hz) ▸ hDx
      have h6 := mixed_five_axis_fibre_capacity b z e hsep hinside hCz hDz
      change (parityBank C (univ.map e) z b).card +
        (parityBank D (univ.map e) z b).card ≤ 6 at h6
      rw [← bank_eq_parityBank C g e hcover b x hz,
        ← bank_eq_parityBank D g e hcover b x hz, ← hBankCard] at h6
      refine ⟨h6, h32, fun h => ?_⟩
      rcases five_one_of_chosen_six b g e hcover hsep hinside x hCx hDx
        (hBankCard.symm.trans h) with h5C | h5D
      · right
        change (bank U g b d).card ≤ 8
        rw [hdD, ← hj]
        have hmiss := hmissing (g j) ((hcover (g j)).mpr ⟨j, rfl⟩)
        exact opposing_neighbour_le_eight b g e hcover hsep hinside hd
          (fun x hx => (hD x hx).le) x j hjA hkA hjk hmiss.1 hmiss.2 h5C.1 hDx
      · left
        change (bank U g b a).card ≤ 8
        rw [haC, ← hi]
        have hmiss := hmissing' (g i) ((hcover (g i)).mpr ⟨i, rfl⟩)
        have hinside' : ∀ T ∈ minimumDisplacements D C b 2, ¬ T ⊆ univ.map e := by
          rw [minimumDisplacements_swap_two D C b]
          exact hinside
        exact opposing_neighbour_le_eight b g e hcover hsep' hinside' hc
          (fun x hx => (hC x hx).le) x i hjA hkA hjk hmiss.1 hmiss.2 h5D.2 hCx
    obtain ⟨hq6, hq32, hq8⟩ := hLocal q hqP i j hi hj
    obtain ⟨hr6, hr32, hr8⟩ := hLocal r hrP l s hl hs
    have hq10 (hqa : 9 ≤ n a) (hqd : 9 ≤ n d) (hq5 : n q = 5) : m q ≤ 10 := by
      obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) q
      obtain ⟨hCq, hDq⟩ := hmixed q hqP
      have hCQ := bank_eq_parityBank C g e hcover b q hz
      have hDQ := bank_eq_parityBank D g e hcover b q hz
      have hCO := bank_eq_parityBank C g e hcover (!b) q hz
      have hDO := bank_eq_parityBank D g e hcover (!b) q hz
      have hCz : (parityBank C A z b).Nonempty := hCQ ▸ hCq
      have hDz : (parityBank D A z b).Nonempty := hDQ ▸ hDq
      have hShape := mixed_five_axis_fibre_shape b z e hsep hinside hCz hDz
      change (parityBank C A z b).card ≤ 5 ∧ (parityBank D A z b).card ≤ 5 ∧
        (parityBank C A z b).card + (parityBank D A z b).card ≤ 6 ∧
        (1 < (parityBank C A z b).card → (parityBank D A z b).card ≤ 2) ∧
        (1 < (parityBank D A z b).card → (parityBank C A z b).card ≤ 2) at hShape
      have hCard (t : Bool) : (bank U g t q).card =
          (bank C g t q).card + (bank D g t q).card := by
        have hUnion : bank U g t q = bank C g t q ∪ bank D g t q := by
          ext u
          simp only [mem_bank, U, mem_union]
          tauto
        rw [hUnion, card_union_of_disjoint]
        exact disjoint_left.mpr fun u hu hv => disjoint_left.mp hCD
          (mem_bank.mp hu).1 (mem_bank.mp hv).1
      have hq5' : (parityBank C A z b).card + (parityBank D A z b).card = 5 := by
        simpa only [n, hCard b, hCQ, hDQ] using hq5
      have hFour : (parityBank C A z b).card = 4 ∨ (parityBank D A z b).card = 4 := by
        have hCpos := card_pos.mpr hCz
        have hDpos := card_pos.mpr hDz
        obtain ⟨_, _, _, hC2, hD2⟩ := hShape
        by_contra! h
        have hCgt : 1 < (parityBank C A z b).card := by omega
        have hDgt : 1 < (parityBank D A z b).card := by omega
        have := hC2 hCgt
        have := hD2 hDgt
        omega
      have ha' : flip a i = q := by rw [← hi, BalancedCriticalSpectrum.flip_flip]
      have hd' : flip d j = q := by rw [← hj, BalancedCriticalSpectrum.flip_flip]
      have hDC := Q9OppositeReceiverCapacity.transverse_disjoint_capacity C D g e hcover b a i hsep
      have hCD' := Q9OppositeReceiverCapacity.transverse_disjoint_capacity D C g e hcover b d j hsep'
      rw [ha', hDO, ← haC] at hDC
      rw [hd', hCO, ← hdD] at hCD'
      have hDC' : n a + (parityBank D A z (!b)).card ≤ 16 := hDC
      have hCD'' : n d + (parityBank C A z (!b)).card ≤ 16 := hCD'
      have hsepFour {x y : Q 9} (hx : x ∈ parityBank C A z b)
          (hy : y ∈ parityBank D A z b) : hammingDist x y = 4 := by
        obtain ⟨hxC, hxF, hxp⟩ := mem_parityBank.mp hx
        obtain ⟨hyD, hyF, hyp⟩ := mem_parityBank.mp hy
        exact five_axis_cross_distance b z A (by simp [A]) hsep hinside hxC hyD hxp hyp hxF hyF
      rw [show m q = (bank U g (!b) q).card from rfl, hCard (!b), hCO, hDO]
      change (parityBank C A z (!b)).card + (parityBank D A z (!b)).card ≤ 10
      rcases hFour with hFour | hFour
      · obtain ⟨x, hx⟩ := hDz
        have h3 := (one_four_opposite_card_bounds b z e hx hFour
          (fun y hy => hammingDist_comm y x ▸ hsepFour hy hx) hsep' hC hD).1
        change (parityBank D A z (!b)).card ≤ 3 at h3
        omega
      · obtain ⟨x, hx⟩ := hCz
        have h3 := (one_four_opposite_card_bounds b z e hx hFour
          (fun y hy => hsepFour hx hy) hsep hD hC).1
        change (parityBank C A z (!b)).card ≤ 3 at h3
        omega
    have h := square_joint_le_ninety_six (n a) (n d) (n q) (n r)
      (m a) (m d) (m q) (m r) (h17 a) (h17 d) hJa hJd
      (hMixedJ q hqP) (hMixedJ r hrP) ⟨hq6, hr6⟩ hq32 hr32
      (fun h => h.elim hq8 hr8) hq10
    simp only [Fin.sum_univ_four]
    dsimp only [a, d, q, r, J] at h ⊢
    omega
  have hsum (v : Q 4 → ℕ) : (∑ k : Fin 4, ∑ r : Fin 4, v (square (k, r))) = ∑ p, v p := by
    calc
      _ = ∑ p : Fin 4 × Fin 4, v (square p) :=
        (Fintype.sum_prod_type (fun p : Fin 4 × Fin 4 => v (square p))).symm
      _ = _ := Equiv.sum_comp square v
  have hbound := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hscore i)
  rw [hsum] at hbound
  have hjoint : (∑ p, J p) = 387 := by
    simp only [J, n, m, sum_add_distrib, ← mul_sum, hSum]
    decide
  rw [hjoint] at hbound
  simp at hbound

#print axioms no_opposite_diagonal_square_partition

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges
