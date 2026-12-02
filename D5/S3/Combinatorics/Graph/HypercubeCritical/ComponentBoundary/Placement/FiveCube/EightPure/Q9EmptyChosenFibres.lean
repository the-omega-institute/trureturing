/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Q9EmptyChosenFibres
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightMonochromaticPure

/-! Empty chosen-parity fibres force three transverse incidences at every
vertex of the opposite parity. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EmptyChosenFibres

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q flip IsBalanced directionEdges direction_edge_count)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCubeComponentBoundary (directions mem_directions)
open Q9IsotropicHuang (parity)
open Q9TransverseEdgeProfile
open Q9InactiveContactFibre (freeEdges)
open private sum_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightMonochromaticPure
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre

open Classical in
private theorem fibre_capacity (S : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hbal : IsBalanced S) (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3) (q : Q 4) :
    (bank S g b q).card + (bank S g (!b) q).card ≤ 17 := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) q
  simpa only [bank_eq_parityBank S g e hcover _ q hz] using
    _root_.FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen
      S (univ.map e) (by simp) z b hbal hdeg

open Classical in
private theorem sum_fibre_card (S : Finset (Q 9)) (g : Fin 4 ↪ Fin 9) (b : Bool) :
    (∑ q : Q 4, ((bank S g b q).card + (bank S g (!b) q).card)) = S.card := by
  simp only [sum_add_distrib, sum_bank]
  simpa only [show ∀ x : Q 9, parity x ≠ b ↔ parity x = !b by
    intro x
    cases b <;> cases parity x <;> decide] using
    (card_filter_add_card_filter_not (s := S) (fun x => parity x = b))

open Classical in
/-- The order and per-fibre capacity force at least three points at every transverse word. -/
theorem fibre_card_ge_three (S : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hbal : IsBalanced S) (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3)
    (hsize : 258 ≤ S.card) (p : Q 4) :
    3 ≤ (bank S g b p).card + (bank S g (!b) p).card := by
  let n (q : Q 4) := (bank S g b q).card + (bank S g (!b) q).card
  have hsum : ∑ q, n q = S.card := sum_fibre_card S g b
  have hrest : (∑ q ∈ (univ : Finset (Q 4)).erase p, n q) ≤ 255 := by
    calc
      _ ≤ ∑ _q ∈ (univ : Finset (Q 4)).erase p, (17 : ℕ) :=
        sum_le_sum (fun q _ => fibre_capacity S b e g hcover hbal hdeg q)
      _ = 255 := by
        rw [sum_const, card_erase_of_mem (mem_univ p), card_univ]
        decide
  have hdecomp := sum_erase_add (univ : Finset (Q 4)) n (mem_univ p)
  rw [hsum] at hdecomp
  change 3 ≤ n p
  omega

open Classical in
private theorem empty_chosen_incidence (S : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hdeg : ∀ x ∈ S, (directions S x).card = 3) (p : Q 4)
    (hp : bank S g b p = ∅) :
    (∑ i : Fin 4, transverseEdgeCount S g (!b) p i) = 3 * (bank S g (!b) p).card := by
  have hFree : freeEdges S (bank S g (!b) p) (univ.map e) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, j⟩ hx
    simp only [freeEdges, product_eq_sprod, mem_filter, mem_product] at hx
    obtain ⟨⟨hxb, hj⟩, hy⟩ := hx
    obtain ⟨_, hpar, hproj⟩ := mem_bank.mp hxb
    have hy' : flip x j ∈ bank S g b p := by
      refine mem_bank.mpr ⟨hy, by rw [parity_flip, hpar, Bool.not_not], ?_⟩
      funext i
      exact (flip_same_fibre hj (g i) ((hcover _).mpr ⟨i, rfl⟩)).trans (congrFun hproj i)
    simpa [hp] using hy'
  have he := sum_transverseEdgeCount_add_freeEdges S hdeg g e hcover (!b) p
  simp only [hFree, card_empty, Nat.add_zero] at he
  exact he

open Classical in
/-- Every opposite vertex in an empty chosen fibre uses three transverse
edges. These edges inject direction by direction into adjacent chosen banks. -/
theorem empty_chosen_transverse_supply (S : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hdeg : ∀ x ∈ S, (directions S x).card = 3) (p : Q 4)
    (hp : bank S g b p = ∅) :
    3 * (bank S g (!b) p).card ≤ ∑ i : Fin 4, (bank S g b (flip p i)).card := by
  have he := empty_chosen_incidence S b e g hcover hdeg p hp
  rw [← he]
  exact sum_le_sum fun i _ => by
    simpa only [Bool.not_not] using (transverseEdgeCount_le_target S g (!b) p i)

open Classical in
/-- An empty chosen-parity fibre in a 258-point balanced cubic support has at
most one empty chosen-parity neighbour. -/
theorem empty_chosen_neighbour_card_le_one (S : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hbal : IsBalanced S) (hdeg : ∀ x ∈ S, (directions S x).card = 3)
    (hsize : 258 ≤ S.card) (p : Q 4) (hp : bank S g b p = ∅) :
    ((univ : Finset (Fin 4)).filter fun i => bank S g b (flip p i) = ∅).card ≤ 1 := by
  have hcard := fibre_card_ge_three S b e g hcover hbal (fun x hx => (hdeg x hx).le) hsize p
  rw [hp, card_empty, Nat.zero_add] at hcard
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (bank S g (!b) p).card by omega)
  obtain ⟨hxS, hpar, hproj⟩ := mem_bank.mp hx
  let I : Finset (Fin 4) := univ.filter (fun i => bank S g b (flip p i) = ∅)
  have hsub : directions S x ⊆ (univ \ I).map g := by
    intro j hj
    have hy := (mem_directions S x j).mp hj
    have hj' : j ∉ univ.map e := by
      intro hjA
      have hy' : flip x j ∈ bank S g b p := by
        refine mem_bank.mpr ⟨hy, by rw [parity_flip, hpar, Bool.not_not], ?_⟩
        funext i
        exact (flip_same_fibre hjA (g i) ((hcover _).mpr ⟨i, rfl⟩)).trans (congrFun hproj i)
      simpa [hp] using hy'
    obtain ⟨i, rfl⟩ := (hcover j).mp hj'
    refine mem_map.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    intro hi
    have hy' := flip_mem_bank hx hy
    rw [Bool.not_not, (mem_filter.mp hi).2] at hy'
    exact notMem_empty _ hy'
  have h := card_le_card hsub
  rw [card_map, hdeg x hxS, card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin] at h
  change I.card ≤ 1
  omega

open Classical in
private theorem empty_chosen_mass_le (S : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hbal : IsBalanced S)
    (hr : ((hypercube 9).induce (S : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : S.card = 258) :
    (∑ p ∈ (univ : Finset (Q 4)).filter (fun p => bank S g b p = ∅),
      ((bank S g b p).card + (bank S g (!b) p).card)) ≤ 57 := by
  let E : Finset (Q 4) := univ.filter (fun p => bank S g b p = ∅)
  let n (q : Q 4) := (bank S g b q).card + (bank S g (!b) q).card
  have hdeg (x : Q 9) (hx : x ∈ S) : (directions S x).card = 3 :=
    BalancedCubeComponentBoundary.regular_directions S hr hx
  have hE (p : Q 4) (hp : p ∈ E) : bank S g b p = ∅ := (mem_filter.mp hp).2
  have hi (p : Q 4) (hp : p ∈ E) :
      (∑ i : Fin 4, transverseEdgeCount S g (!b) p i) = 3 * n p := by
    simpa only [n, hE p hp, card_empty, Nat.zero_add] using
      empty_chosen_incidence S b e g hcover hdeg p (hE p hp)
  have hEedge : (∑ p ∈ E, ∑ i : Fin 4, transverseEdgeCount S g (!b) p i) =
      3 * ∑ p ∈ E, n p := by
    rw [mul_sum]
    exact sum_congr rfl hi
  have hTrans : (∑ p : Q 4, ∑ i : Fin 4, transverseEdgeCount S g (!b) p i) = 172 := by
    rw [sum_comm]
    have haxis (i : Fin 4) : (∑ p : Q 4, transverseEdgeCount S g (!b) p i) = 43 := by
      rw [sum_transverseEdgeCount_eq_directionEdges]
      have h := direction_edge_count (d := 3) S hr hbal (g i)
      omega
    simp only [haxis, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  have hBound := sum_le_sum_of_subset_of_nonneg (f := fun p : Q 4 =>
    ∑ i : Fin 4, transverseEdgeCount S g (!b) p i) (subset_univ E) (by intros; exact Nat.zero_le _)
  rw [hEedge, hTrans] at hBound
  change (∑ p ∈ E, n p) ≤ 57
  omega

open Classical in
/-- Empty chosen-parity fibres consume at least three transverse edges per
opposite vertex. The total direction budget allows at most four such fibres. -/
theorem empty_chosen_card_le_four (S : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hbal : IsBalanced S)
    (hr : ((hypercube 9).induce (S : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : S.card = 258) :
    ((univ : Finset (Q 4)).filter (fun p => bank S g b p = ∅)).card ≤ 4 := by
  let E : Finset (Q 4) := univ.filter (fun p => bank S g b p = ∅)
  let n (q : Q 4) := (bank S g b q).card + (bank S g (!b) q).card
  have hdeg (x : Q 9) (hx : x ∈ S) : (directions S x).card = 3 :=
    BalancedCubeComponentBoundary.regular_directions S hr hx
  have hBound : (∑ p ∈ E, n p) ≤ 57 :=
    empty_chosen_mass_le S b e g hcover hbal hr hsize
  have hNot : (∑ p ∈ univ \ E, n p) ≤ 17 * (16 - E.card) := calc
    _ ≤ ∑ _p ∈ (univ : Finset (Q 4)) \ E, (17 : ℕ) :=
      sum_le_sum (fun p _ => fibre_capacity S b e g hcover hbal (fun x hx => (hdeg x hx).le) p)
    _ = _ := by
      rw [sum_const, card_sdiff_of_subset (subset_univ E), card_univ]
      have h16 : Fintype.card (Q 4) = 16 := by decide
      rw [h16, Nat.nsmul_eq_mul, Nat.mul_comm]
  have htotal : ∑ p, n p = 258 := (sum_fibre_card S g b).trans hsize
  have hparts := sum_sdiff (f := n) (subset_univ E)
  rw [htotal] at hparts
  have hsizeE := card_le_card (subset_univ E)
  have h16 : (univ : Finset (Q 4)).card = 16 := by decide
  rw [h16] at hsizeE
  change E.card ≤ 4
  omega

open Classical in
/-- The centre's cubic degree limits the joint occupancy of its transverse
closed star. The centre enters with coefficient six. -/
theorem closed_star_joint_le (S : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hbal : IsBalanced S) (hdeg : ∀ x ∈ S, (directions S x).card = 3) (p : Q 4) :
    let J (q : Q 4) := 2 * (bank S g b q).card + (bank S g (!b) q).card
    6 * J p + (∑ i : Fin 4, J (flip p i)) ≤ 289 := by
  intro J
  let n (q : Q 4) := (bank S g b q).card
  let m (q : Q 4) := (bank S g (!b) q).card
  have hcap (q : Q 4) : n q + m q ≤ 17 :=
    fibre_capacity S b e g hcover hbal (fun x hx => (hdeg x hx).le) q
  have hJm (q : Q 4) : J q + m q ≤ 34 := by
    change 2 * n q + m q + m q ≤ 34
    have := hcap q
    omega
  have hJc : J p ≤ n p + 17 := by
    change 2 * n p + m p ≤ n p + 17
    have := hcap p
    omega
  have hb := cubic_bank_incidence_balance S hdeg g e hcover b p
  change _ + 3 * m p = _ + 3 * n p at hb
  have ht : (∑ i : Fin 4, transverseEdgeCount S g b p i) ≤ ∑ i : Fin 4, m (flip p i) :=
    sum_le_sum (fun i _ => transverseEdgeCount_le_target S g b p i)
  have hs := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hJm (flip p i))
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hs
  have hcp := hJm p
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EmptyChosenFibres
