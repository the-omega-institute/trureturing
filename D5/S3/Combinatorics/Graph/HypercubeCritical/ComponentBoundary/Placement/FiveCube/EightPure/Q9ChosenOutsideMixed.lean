/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Q9ChosenOutsideMixed
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightMonochromaticPure
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9UniqueEdgeSupplies

/-! Chosen mass outside the mixed transverse fibres. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced directionEdges direction_edge_count)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9TransverseEdgeProfile (bank mem_bank bank_eq_parityBank)
open Q9MinimumDistanceOperator (minimumDisplacements)
open private parity_filter_card mixed_bank_joint_le_twenty_one from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram
open private mixed_opposite_budget sum_bank from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightMonochromaticPure

open Classical in
/-- Each colour of a cubic 258-point candidate contributes at least three
chosen points outside the mixed fibres. The bound allows empty fibres. -/
theorem chosen_outside_mixed_ge_three {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hCnonempty : C.Nonempty) (P : Finset (Q 4))
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty)
    (hsize : C.card + D.card = 258) :
    3 ≤ ∑ p ∈ P, (bank C g b p).card := by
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
  have hcard : M.card + P.card = 16 := by
    have h := card_sdiff_add_card_eq_card (subset_univ P)
    change M.card + P.card = (univ : Finset (Q 4)).card at h
    exact h.trans (by decide)
  have hMixedJ (p : Q 4) (hp : p ∈ M) : 2 * n p + m p ≤ 21 := by
    have h := hmixed p (mem_sdiff.mp hp).2
    exact mixed_bank_joint_le_twenty_one b g e hcover hsep hinside hc hd hC hD p h.1 h.2 (h17 p)
  have hMixSum := sum_le_sum hMixedJ
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul] at hMixSum
  have hPureSum := sum_le_sum (s := P) (fun p _ => h17 p)
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at hPureSum
  have hnSplit := sum_sdiff (f := n) (subset_univ P)
  have hmSplit := sum_sdiff (f := m) (subset_univ P)
  change (∑ p ∈ M, n p) + (∑ p ∈ P, n p) = _ at hnSplit
  change (∑ p ∈ M, m p) + (∑ p ∈ P, m p) = _ at hmSplit
  have hOut : (∑ p ∈ P, d p) + 13 * M.card ≤ 157 := by
    have hSub (p : Q 4) : d p ≤ m p := card_le_card (fun x hx =>
      mem_bank.mpr ⟨mem_union_right C (mem_bank.mp hx).1, (mem_bank.mp hx).2⟩)
    have hSum := sum_le_sum (s := P) (fun p _ => hSub p)
    omega
  have hMixBudget := sum_le_sum (s := M) (fun p hp =>
    mixed_opposite_budget b g e hcover hsep hinside hC hD p
      (hmixed p (mem_sdiff.mp hp).2).1 (hmixed p (mem_sdiff.mp hp).2).2)
  change (∑ p ∈ M, (d p + 2 * c p)) ≤ _ at hMixBudget
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul] at hMixBudget
  have hCcut := sum_sdiff (f := c) (subset_univ P)
  change (∑ p ∈ M, c p) + (∑ p ∈ P, c p) = _ at hCcut
  rw [sum_bank] at hCcut
  have hDcut := sum_sdiff (f := d) (subset_univ P)
  change (∑ p ∈ M, d p) + (∑ p ∈ P, d p) = _ at hDcut
  rw [sum_bank] at hDcut
  have hCountC := parity_filter_card C b hrC
  have hCountD := parity_filter_card D (!b) hrD
  have hSizeU : U.card = 258 := by
    rw [show U = C ∪ D from rfl, card_union_of_disjoint hDis, hsize]
  have hOrder := Q9UniqueEdgeSupplies.direction_ge_eleven hsep hCnonempty
    hc hrC hSizeU (fun x hx => (hReg x hx).le)
  have hDir := direction_edge_count (d := 3) C hrC hc 0
  change 3 ≤ ∑ p ∈ P, c p
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges
