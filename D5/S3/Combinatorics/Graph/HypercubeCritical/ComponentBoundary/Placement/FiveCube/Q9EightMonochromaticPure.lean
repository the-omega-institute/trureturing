/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightMonochromaticPure
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixed fibre separation limits the opposing parity budget and excludes eight pure fibres of one colour. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9UniqueEdgeOfGeometry

/-! If eight pure fibres have the same colour, the other component must fit its
entire chosen parity into the eight mixed fibres. The free stars of those
chosen points leave too few opposite slots for the first component. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced directionEdges direction_edge_count)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9FibreTransverseDegree (parityBank)
open Q9TransverseEdgeProfile (bank mem_bank bank_eq_parityBank)
open Q9MinimumDistanceOperator (minimumDisplacements)
open private parity_filter_card mixed_bank_joint_le_twenty_one from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram
open private mixed_five_axis_fibre_shape five_axis_cross_distance from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private one_four_opposite_card_bounds from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MixedFibreOccupancy
open private full_minority_card_le_three from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixPureEndpointSupply

open Classical in
/-- Each chosen vertex of one colour uses at least two units of the mixed
capacity available for the other colour's opposite bank. -/
private theorem mixed_opposite_budget {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hC : ∀ x ∈ C, (directions C x).card = 3)
    (hD : ∀ x ∈ D, (directions D x).card = 3) (p : Q 4)
    (hCp : (bank C g b p).Nonempty) (hDp : (bank D g b p).Nonempty) :
    (bank D g (!b) p).card + 2 * (bank C g b p).card ≤ 13 := by
  let n := (bank C g b p).card
  let m := (bank D g (!b) p).card
  change m + 2 * n ≤ 13
  have h1 : m ≤ 11 :=
    Q9OppositeReceiverCapacity.free_star_opposite_capacity C D g e hcover b p hCp hsep
  have ⟨h2, h3⟩ := Q9OppositeReceiverCapacity.free_stars_opposite_capacity C D g e hcover b p hsep
  change (2 ≤ n → m ≤ 8) at h2
  change (3 ≤ n → m ≤ 7) at h3
  by_cases hn2 : n ≤ 1
  · omega
  by_cases hn3 : n = 2
  · have hm := h2 (by omega)
    omega
  by_cases hn4 : n = 3
  · have hm := h3 (by omega)
    omega
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  have hnDef : n = (parityBank C (univ.map e) z b).card :=
    congrArg Finset.card (bank_eq_parityBank C g e hcover b p hz)
  have hmDef : m = (parityBank D (univ.map e) z (!b)).card :=
    congrArg Finset.card (bank_eq_parityBank D g e hcover (!b) p hz)
  rw [bank_eq_parityBank C g e hcover b p hz] at hCp
  rw [bank_eq_parityBank D g e hcover b p hz] at hDp
  have hn5 : n ≤ 5 := by
    rw [hnDef]
    exact (mixed_five_axis_fibre_shape b z e hsep hinside hCp hDp).1
  obtain ⟨x, hx⟩ := hDp
  obtain ⟨hxD, hxF, hxb⟩ := mem_parityBank.mp hx
  have hcross (y : Q 9) (hy : y ∈ parityBank C (univ.map e) z b) :
      hammingDist x y = 4 := by
    obtain ⟨hyC, hyF, hyb⟩ := mem_parityBank.mp hy
    rw [hammingDist_comm]
    exact five_axis_cross_distance b z _ (by simp) hsep hinside hyC hxD hyb hxb hyF hxF
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) : 2 ≤ hammingDist x y := by
    rw [hammingDist_comm]
    exact hsep y hy x hx
  have hm3 : m ≤ 3 := by
    rw [hmDef]
    by_cases hn : n = 4
    · exact (one_four_opposite_card_bounds b z e hx (hnDef.symm.trans hn)
        hcross hsep' hC hD).1
    · exact full_minority_card_le_three b z e hx (hnDef.symm.trans (by omega))
        hcross hsep' hD
  omega

private theorem sum_bank (S : Finset (Q 9)) (g : Fin 4 ↪ Fin 9) (t : Bool) :
    (∑ p : Q 4, (bank S g t p).card) = (S.filter (fun x => parity x = t)).card :=
  (card_eq_sum_card_fiberwise (f := fun x : Q 9 => x ∘ g)
    (s := S.filter fun x => parity x = t) (t := (univ : Finset (Q 4)))
    (fun _ _ => mem_univ _)).symm

open Classical in
/-- A two-colour cubic candidate of order 258 with eight mixed fibres
cannot have all eight of its pure fibres of one colour. -/
theorem no_monochromatic_eight_pure {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (P : Finset (Q 4)) (hP : P.card = 8)
    (hpure : ∀ p ∈ P, bank C g b p = ∅)
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty)
    (hsize : C.card + D.card = 258) : False := by
  let U := C ∪ D
  let M := (univ : Finset (Q 4)) \ P
  let n (p : Q 4) := (bank U g b p).card
  let m (p : Q 4) := (bank U g (!b) p).card
  let c (p : Q 4) := (bank C g b p).card
  let d (p : Q 4) := (bank D g (!b) p).card
  have hC := fun x hx => regular_directions C hrC (x := x) hx
  have hD := fun x hx => regular_directions D hrD (x := x) hx
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) : 2 ≤ hammingDist x y := by
    rw [hammingDist_comm]
    exact hsep y hy x hx
  have hDis : Disjoint C D := disjoint_left.mpr fun x hx hy => by
    have h := hsep x hx x hy
    simp at h
  have hNoFlip (S T : Finset (Q 9)) (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y)
      (x : Q 9) (i : Fin 9) (hx : x ∈ S) : BalancedCriticalSpectrum.flip x i ∉ T := by
    intro hy
    have h := hST x hx _ hy
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hReg (x : Q 9) (hx : x ∈ U) : (directions U x).card = 3 := by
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
  have hBalanced : IsBalanced U := balanced_union hDis (fun x hx y hy h => by
    change hammingDist x y = 1 at h
    have := hsep x hx y hy
    omega) hc hd
  have h17 (p : Q 4) : n p + m p ≤ 17 := by
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    simp only [n, m, bank_eq_parityBank U g e hcover _ p hz]
    exact _root_.FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen
      U (univ.map e) (by simp) z b hBalanced (fun x hx => (hReg x hx).le)
  have hTotal (t : Bool) : (∑ p : Q 4, (bank U g t p).card) = 129 := by
    rw [sum_bank, show U = C ∪ D from rfl, filter_union, card_union_of_disjoint]
    · have ha := parity_filter_card C t hrC
      have hb := parity_filter_card D t hrD
      omega
    · exact disjoint_left.mpr fun x hx hy =>
        disjoint_left.mp hDis (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have hnTotal : (∑ p, n p) = 129 := hTotal b
  have hmTotal : (∑ p, m p) = 129 := hTotal (!b)
  have hmcard : M.card = 8 := by
    change (univ \ P).card = 8
    rw [card_sdiff_of_subset (subset_univ P), card_univ, hP]
    decide
  have hMixedJ (p : Q 4) (hp : p ∈ M) : 2 * n p + m p ≤ 21 := by
    have h := hmixed p (mem_sdiff.mp hp).2
    exact mixed_bank_joint_le_twenty_one b g e hcover hsep hinside hc hd hC hD p h.1 h.2 (h17 p)
  have hMixSum := sum_le_sum hMixedJ
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul, hmcard] at hMixSum
  have hPureSum := sum_le_sum (s := P) (fun p _ => h17 p)
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, hP] at hPureSum
  have hnSplit := sum_sdiff (f := n) (subset_univ P)
  have hmSplit := sum_sdiff (f := m) (subset_univ P)
  change (∑ p ∈ M, n p) + (∑ p ∈ P, n p) = _ at hnSplit
  change (∑ p ∈ M, m p) + (∑ p ∈ P, m p) = _ at hmSplit
  have hOut : (∑ p ∈ P, d p) ≤ 53 := by
    have hSub (p : Q 4) : d p ≤ m p := card_le_card (fun x hx =>
      mem_bank.mpr ⟨mem_union_right C (mem_bank.mp hx).1, (mem_bank.mp hx).2⟩)
    have hSum := sum_le_sum (s := P) (fun p _ => hSub p)
    omega
  have hMixBudget := sum_le_sum (s := M) (fun p hp =>
    mixed_opposite_budget b g e hcover hsep hinside hC hD p
      (hmixed p (mem_sdiff.mp hp).2).1 (hmixed p (mem_sdiff.mp hp).2).2)
  change (∑ p ∈ M, (d p + 2 * c p)) ≤ _ at hMixBudget
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul, hmcard] at hMixBudget
  have hChosenC (p : Q 4) (hp : p ∈ P) : c p = 0 := by simp [c, hpure p hp]
  have hCcut := sum_sdiff (f := c) (subset_univ P)
  change (∑ p ∈ M, c p) + (∑ p ∈ P, c p) = _ at hCcut
  rw [sum_eq_zero hChosenC, add_zero, sum_bank] at hCcut
  have hDcut := sum_sdiff (f := d) (subset_univ P)
  change (∑ p ∈ M, d p) + (∑ p ∈ P, d p) = _ at hDcut
  rw [sum_bank] at hDcut
  have hCountC := parity_filter_card C b hrC
  have hCountD := parity_filter_card D (!b) hrD
  have hSizeU : U.card = 258 := by
    rw [show U = C ∪ D from rfl, card_union_of_disjoint hDis, hsize]
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨x, hx⟩ := (hmixed p (mem_sdiff.mp hp).2).1
  have hOrder := Q9UniqueEdgeSupplies.direction_ge_eleven hsep ⟨x, (mem_bank.mp hx).1⟩
    hc hrC hSizeU (fun x hx => (hReg x hx).le)
  have hDir := direction_edge_count (d := 3) C hrC hc 0
  omega

#print axioms no_monochromatic_eight_pure

open Classical in
/-- The eight occupied pure fibres of a candidate cannot form a connected
induced subgraph of the transverse four-cube. -/
theorem eight_pure_transverse_disconnected {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (P : Finset (Q 4)) (hP : P.card = 8) (colour : Q 4 → Bool)
    (hpure : ∀ p ∈ P, if colour p then bank C g b p = ∅ else bank D g b p = ∅)
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty)
    (hsize : C.card + D.card = 258)
    (hOccupied : ∀ p ∈ P, (bank (C ∪ D) g b p).Nonempty)
    : ¬ ((hypercube 4).induce (P : Set (Q 4))).Connected := by
  intro hConnected
  let G := (hypercube 4).induce (P : Set (Q 4))
  have hStep {x y : (P : Set (Q 4))} (hxy : G.Adj x y) : colour x = colour y :=
    no_opposite_pure_edges b g e hcover hsep hinside hc hd hrC hrD hj hk hjk hmissing
      P hP colour hpure hmixed hsize hOccupied x.property y.property hxy
  have hWalk {x y : (P : Set (Q 4))} (w : G.Walk x y) : colour x = colour y := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hStep h).trans ih
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.card by omega)
  let p' : (P : Set (Q 4)) := ⟨p, hp⟩
  have hSame (q : Q 4) (hq : q ∈ P) : colour q = colour p := by
    obtain ⟨w⟩ := hConnected.preconnected (⟨q, hq⟩ : (P : Set (Q 4))) p'
    exact hWalk w
  cases hColour : colour p
  · have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) : 2 ≤ hammingDist x y := by
      rw [hammingDist_comm]
      exact hsep y hy x hx
    have hinside' : ∀ T ∈ minimumDisplacements D C b 2, ¬ T ⊆ univ.map e := by
      rw [minimumDisplacements_swap_two D C b]
      exact hinside
    exact no_monochromatic_eight_pure b g e hcover hsep' hinside' hd hc hrD hrC P hP
      (fun q hq => by simpa only [hSame q hq, hColour, Bool.false_eq_true, ↓reduceIte] using hpure q hq)
      (fun q hq => (hmixed q hq).symm) (by omega)
  · exact no_monochromatic_eight_pure b g e hcover hsep hinside hc hd hrC hrD P hP
      (fun q hq => by simpa only [hSame q hq, hColour, ↓reduceIte] using hpure q hq)
      hmixed hsize

#print axioms eight_pure_transverse_disconnected

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges
