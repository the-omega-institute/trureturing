/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9PureFibreEdgeCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Parity holes and signed cut energy bound the free edges of pure fibres. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveAxisMajorityCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.HuangThreeColumnIntegrality
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedCutEnergy
import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.BinaryCubeKernelSupport

/-! With at most three holes in a parity half-fibre, few vertices on the
opposite parity can have subcubic degree in the free directions. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity

open Finset
open scoped symmDiff
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip directionEndpoints directionEdges direction_edge_count)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective regular_directions)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (freeEdges restrictToFibre sameFibre)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9WeightedCutEnergy (directedPairCount cut_direction_energy)
open HuangThreeColumnIntegrality (neighbors mem_neighbors common_neighbors_card_le_two
  triple_common_neighbor)
open CoordinateHalves.BinaryCubeKernelSupport (cubeFinsetEquiv cubeFinsetEquiv_flip)
open private freeEdges_le_degree_sum flip_same_fibre closedPattern from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private endpoint_card_twice from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum
open private regular_parity_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9BoundaryGram
open private paritySide from D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeLowerBound
open private directedPairCount_symm from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedCutEnergy
open private even even_bounds wordPoint wordPoint_injOn wordPoint_surj wordPoint_sameFibre
  wordPoint_mem_even from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveAxisExcessCycles

open Classical in
private theorem five_axis_parity_fibre_card (e : Fin 5 ↪ Fin 9) (z : Q 9) (b : Bool) :
    ((restrictToFibre univ (univ.map e) z).filter (fun x => parity x = b)).card = 16 := by
  let base := if parity z = b then z else flip z (e 0)
  have hpar : parity base = b := by
    cases hz : parity z <;> cases b <;> simp [base, hz, parity_flip]
  have hbase : sameFibre (univ.map e) z base := by
    by_cases h : parity z = b
    · simp [base, h, sameFibre]
    · have h0 : e 0 ∈ univ.map e := mem_map.mpr ⟨0, mem_univ _, rfl⟩
      simpa only [base, if_neg h] using (flip_same_fibre (z := z) h0)
  have heven : even.toFinset.card = 16 := by decide
  rw [← heven]
  symm
  refine card_bij (fun w _ => wordPoint e base w) ?_ ?_ ?_
  · intro w hw
    have hw' := List.mem_toFinset.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun k hk =>
      (wordPoint_sameFibre e base w hk).trans (hbase k hk)⟩,
      ((wordPoint_mem_even e base (even_bounds w hw')).mp hw').trans hpar⟩
  · intro w hw v hv he
    exact wordPoint_injOn e base (even_bounds w (List.mem_toFinset.mp hw))
      (even_bounds v (List.mem_toFinset.mp hv)) he
  · intro x hx
    obtain ⟨hxF, hxB⟩ := mem_filter.mp hx
    have hxbase (k : Fin 9) (hk : k ∉ univ.map e) : x k = base k :=
      ((mem_filter.mp hxF).2 k hk).trans (hbase k hk).symm
    obtain ⟨w, hw, rfl⟩ := wordPoint_surj e base x hxbase
    exact ⟨w, List.mem_toFinset.mpr ((wordPoint_mem_even e base hw).mpr
      (hxB.trans hpar.symm)), rfl⟩

private theorem three_small_union {α : Type*} [DecidableEq α] (A B C : Finset α)
    (ha : A.card ≤ 2) (hb : B.card ≤ 2) (hc : C.card ≤ 2)
    (hcommon : A.Nonempty → B.Nonempty → C.Nonempty → ∃ v ∈ A, v ∈ B ∧ v ∈ C) :
    (A ∪ B ∪ C).card ≤ 4 := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · by_cases hC : C.Nonempty
      · obtain ⟨v, hva, hvb, hvc⟩ := hcommon hA hB hC
        have hsub : (A ∪ B ∪ C).erase v ⊆ A.erase v ∪ B.erase v ∪ C.erase v := by
          intro u hu
          simp only [mem_erase, mem_union] at hu ⊢
          tauto
        have hcard := card_le_card hsub
        have hsum := card_union_le (A.erase v ∪ B.erase v) (C.erase v)
        have hab := card_union_le (A.erase v) (B.erase v)
        have ha' := card_erase_add_one hva
        have hb' := card_erase_add_one hvb
        have hc' := card_erase_add_one hvc
        have htotal := card_erase_add_one
          (mem_union_right (A ∪ B) hvc : v ∈ A ∪ B ∪ C)
        omega
      · rw [not_nonempty_iff_eq_empty.mp hC, union_empty]
        exact (card_union_le A B).trans (by omega)
    · rw [not_nonempty_iff_eq_empty.mp hB, union_empty]
      exact (card_union_le A C).trans (by omega)
  · rw [not_nonempty_iff_eq_empty.mp hA, empty_union]
    exact (card_union_le B C).trans (by omega)

open Classical in
/-- At most three holes allow at most twice one less than their number of
centres adjacent to two distinct holes. -/
theorem small_hole_centers {n : ℕ} (H T : Finset (Finset (Fin n))) (hH : H.card ≤ 3)
    (hT : ∀ z ∈ T, ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ z ∈ neighbors a ∩ neighbors b) :
    T.card ≤ 2 * (H.card - 1) := by
  have hp : T.Nonempty → 2 ≤ H.card := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha, b, hb, hab, _⟩ := hT z hz
    exact one_lt_card_iff.mpr ⟨a, b, ha, hb, hab⟩
  by_cases hn : 2 ≤ H.card
  · by_cases htwo : H.card = 2
    · obtain ⟨a, b, hab, hEq⟩ := card_eq_two.mp htwo
      have hsub : T ⊆ neighbors a ∩ neighbors b := by
        intro z hz
        obtain ⟨x, hx, y, hy, hxy, hnz⟩ := hT z hz
        simp only [hEq, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hnz
        · simpa only [inter_comm] using hnz
        · exact (hxy rfl).elim
      have hb := (card_le_card hsub).trans (common_neighbors_card_le_two hab)
      omega
    · have hthree : H.card = 3 := by omega
      obtain ⟨a, b, c, hab, hac, hbc, hEq⟩ := card_eq_three.mp hthree
      let A := neighbors a ∩ neighbors b
      let B := neighbors a ∩ neighbors c
      let C := neighbors b ∩ neighbors c
      have hsub : T ⊆ A ∪ B ∪ C := by
        intro z hz
        obtain ⟨x, hx, y, hy, hxy, hnz⟩ := hT z hz
        simp only [hEq, mem_insert, mem_singleton] at hx hy
        simp only [A, B, C, mem_union, mem_inter] at hnz ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> tauto
      have hcommon (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) :
          ∃ v ∈ A, v ∈ B ∧ v ∈ C := by
        obtain ⟨v, hva, hvb, hvc⟩ := triple_common_neighbor hab hac hbc ha hb hc
        exact ⟨v, mem_inter.mpr ⟨hva, hvb⟩, mem_inter.mpr ⟨hva, hvc⟩,
          mem_inter.mpr ⟨hvb, hvc⟩⟩
      have hb := (card_le_card hsub).trans (three_small_union A B C
        (common_neighbors_card_le_two hab) (common_neighbors_card_le_two hac)
        (common_neighbors_card_le_two hbc) hcommon)
      omega
  · have he : T = ∅ := not_nonempty_iff_eq_empty.mp (fun h => hn (hp h))
    simp [he]

open Classical in
private theorem few_holes_bound_with_missing_centres
    (S : Finset (Q 9)) (A : Finset (Fin 9)) (hA : A.card = 5)
    (z : Q 9) (b : Bool) (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3)
    (B : Finset (Q 9)) (hdis : Disjoint S B)
    (hB : ∀ y ∈ B, sameFibre A z y ∧ parity y = !b ∧
      2 ≤ (A.filter (fun i => flip y i ∉ S)).card) :
    let L := (restrictToFibre S A z).filter (fun x => parity x = b)
    let H := (restrictToFibre univ A z).filter (fun x => parity x = b ∧ x ∉ S)
    H.card ≤ 3 → (freeEdges S L A).card + 3 * B.card ≤ 6 * (H.card - 1) := by
  intro L H hsmall
  let P := S.filter (fun y => sameFibre A z y ∧ parity y = !b)
  let g := cubeFinsetEquiv 9
  have hcenters : ((P ∪ B).map g.toEmbedding).card ≤
      2 * ((H.map g.toEmbedding).card - 1) := by
    apply small_hole_centers _ _ (by simpa using hsmall)
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hu
    let K := A.filter (fun i => flip y i ∉ S)
    obtain ⟨hyF, hyB, hc⟩ : sameFibre A z y ∧ parity y = !b ∧ 2 ≤ K.card := by
      rcases mem_union.mp hy with hyP | hyB
      · obtain ⟨hyS, hyF, hyB⟩ := mem_filter.mp hyP
        refine ⟨hyF, hyB, ?_⟩
        have hsplit := card_filter_add_card_filter_not (s := A) (fun i => flip y i ∈ S)
        rw [hA] at hsplit
        have hsub : (A.filter (fun i => flip y i ∈ S)) ⊆ directions S y :=
          fun i hi => (mem_directions S y i).mpr (mem_filter.mp hi).2
        have hbound := (card_le_card hsub).trans (hdeg y hyS)
        change _ + K.card = 5 at hsplit
        omega
      · exact hB y hyB
    obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp hc
    have hhole (k : Fin 9) (hk : k ∈ K) : flip y k ∈ H := by
      obtain ⟨hkA, hkS⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · intro l hl
        exact (flip_same_fibre hkA l hl).trans (hyF l hl)
      · exact ⟨by rw [parity_flip, hyB, Bool.not_not], hkS⟩
    have hne (k : Fin 9) : g y ∈ neighbors (g (flip y k)) := by
      apply mem_image.mpr
      refine ⟨k, mem_univ _, ?_⟩
      change cubeFinsetEquiv 9 (flip y k) ∆ {k} = cubeFinsetEquiv 9 y
      rw [← cubeFinsetEquiv_flip, BalancedCriticalSpectrum.flip_flip]
    exact ⟨g (flip y i), mem_map.mpr ⟨_, hhole i hi, rfl⟩,
      g (flip y j), mem_map.mpr ⟨_, hhole j hj, rfl⟩,
      fun he => hij (flip_injective y (g.injective he)), mem_inter.mpr ⟨hne i, hne j⟩⟩
  have hPB : Disjoint P B :=
    disjoint_of_subset_left (filter_subset _ _) hdis
  have hP : P.card + B.card ≤ 2 * (H.card - 1) := by
    simpa only [card_map, card_union_of_disjoint hPB] using hcenters
  let rev (p : Q 9 × Fin 9) : Q 9 × Fin 9 := (flip p.1 p.2, p.2)
  have hinj : Function.Injective rev := by
    apply Function.Involutive.injective
    intro ⟨x, i⟩
    simp [rev]
  have hsubset : (freeEdges S L A).image rev ⊆ freeEdges S P A := by
    intro q hq
    obtain ⟨⟨x, i⟩, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hxa, hiS⟩ := mem_filter.mp hp
    obtain ⟨hx, hiA⟩ := mem_product.mp hxa
    obtain ⟨hxf, hxb⟩ := mem_filter.mp hx
    obtain ⟨hxS, hxF⟩ := mem_filter.mp hxf
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hiS, ?_⟩, hiA⟩, ?_⟩
    · refine ⟨?_, by rw [parity_flip, hxb]⟩
      intro j hj
      exact (flip_same_fibre hiA j hj).trans (hxF j hj)
    · simpa [rev] using hxS
  have he := (card_le_card hsubset).trans
    (freeEdges_le_degree_sum (fun x hx => hdeg x (mem_filter.mp hx).1))
  rw [card_image_of_injective _ hinj] at he
  omega

open Classical in
/-- Free edges in a subcubic component with at most three holes on a
five-axis parity fibre satisfy an upper bound determined by those holes. -/
theorem few_holes_bound_freeEdges (S : Finset (Q 9)) (A : Finset (Fin 9)) (hA : A.card = 5)
    (z : Q 9) (b : Bool) (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3) :
    let L := (restrictToFibre S A z).filter (fun x => parity x = b)
    let H := (restrictToFibre univ A z).filter (fun x => parity x = b ∧ x ∉ S)
    H.card ≤ 3 → (freeEdges S L A).card ≤ 6 * (H.card - 1) := by
  simpa using few_holes_bound_with_missing_centres S A hA z b hdeg ∅ (by simp) (by simp)

open Classical in
/-- A missing opposite-parity vertex with two missing neighbours consumes one
of the available centres and lowers the small-hole edge bound by three. -/
theorem few_holes_bound_freeEdges_of_missing_centre
    (S : Finset (Q 9)) (A : Finset (Fin 9)) (hA : A.card = 5)
    (z : Q 9) (b : Bool) (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3)
    {y : Q 9} (hy : y ∉ S) (hyf : sameFibre A z y) (hyp : parity y = !b)
    {j k : Fin 9} (hj : j ∈ A) (hk : k ∈ A) (hjk : j ≠ k)
    (hjS : flip y j ∉ S) (hkS : flip y k ∉ S) :
    let L := (restrictToFibre S A z).filter (fun x => parity x = b)
    let H := (restrictToFibre univ A z).filter (fun x => parity x = b ∧ x ∉ S)
    H.card ≤ 3 → (freeEdges S L A).card + 6 ≤ 5 * H.card := by
  intro L H hsmall
  have hp : 2 ≤ (A.filter (fun i => flip y i ∉ S)).card :=
    one_lt_card_iff.mpr ⟨j, k, mem_filter.mpr ⟨hj, hjS⟩, mem_filter.mpr ⟨hk, hkS⟩, hjk⟩
  have h := few_holes_bound_with_missing_centres S A hA z b hdeg {y}
    (by simpa using hy) (by simpa using And.intro hyf (And.intro hyp hp)) hsmall
  change (freeEdges S L A).card + 3 * ({y} : Finset (Q 9)).card ≤ 6 * (H.card - 1) at h
  simp only [card_singleton, mul_one] at h
  have hH {i : Fin 9} (hi : i ∈ A) (hiS : flip y i ∉ S) : flip y i ∈ H := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro l hl
      exact (flip_same_fibre hi l hl).trans (hyf l hl)
    · exact ⟨by rw [parity_flip, hyp, Bool.not_not], hiS⟩
  have htwo : 2 ≤ H.card := one_lt_card_iff.mpr
    ⟨_, _, hH hj hjS, hH hk hkS, fun he => hjk (flip_injective y he)⟩
  omega

open Classical in
/-- With at most three holes, a pure side facing the opposite component
across two forbidden parity corrections contributes at most three edges
for two holes and nine edges for three holes. -/
theorem adjacent_fibre_small_hole_edge_capacity {C D : Finset (Q 9)} (b : Bool) {x : Q 9}
    (hx : x ∈ C) (hp : parity x = b)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, 2 ≤ hammingDist u v)
    (A : Finset (Fin 9)) (hA : A.card = 5) {i j k : Fin 9}
    (hi : i ∉ A) (hj : j ∈ A) (hk : k ∈ A) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hdeg : ∀ v ∈ D, (directions D v).card ≤ 3) :
    let y := flip x i
    let L := (restrictToFibre D A y).filter (fun v => parity v = b)
    let H := (restrictToFibre univ A y).filter (fun v => parity v = b ∧ v ∉ D)
    H.card ≤ 3 → (freeEdges D L A).card + 6 ≤ 5 * H.card := by
  have hne (l : Fin 9) (hl : l ∈ A) : i ≠ l := fun he => hi (he.symm ▸ hl)
  obtain ⟨hy, hpar, hjD, hkD⟩ :=
    Q9InactiveContactFibre.adjacent_fibre_missing_centre b hx hp hsep
      (hne j hj) (hne k hk) hmj hmk
  exact few_holes_bound_freeEdges_of_missing_centre D A hA (flip x i) b hdeg
    hy (fun _ _ => rfl) hpar hj hk hjk hjD hkD

open scoped BigOperators in
/-- Eleven holes spread among pure fibres, with at least four of those fibres
having two or more holes, allow at most sixty edges in the free directions. -/
theorem pure_edge_budget {α : Type*} (P : Finset α) (holes edges : α → ℕ)
    (hbudget : (∑ p ∈ P, holes p) ≤ 11)
    (hboundary : 4 ≤ (P.filter (fun p => 2 ≤ holes p)).card)
    (hsmall : ∀ p ∈ P, holes p ≤ 3 → edges p ≤ 6 * (holes p - 1))
    (hdeg : ∀ p ∈ P, edges p ≤ 3 * (16 - holes p)) :
    (∑ p ∈ P, edges p) ≤ 60 := by
  let flag (k : ℕ) (p : α) : ℕ := if k ≤ holes p then 1 else 0
  let B := P.filter (fun p => 2 ≤ holes p)
  let H := P.filter (fun p => 4 ≤ holes p)
  have hcounts : 2 * B.card + 2 * H.card ≤ ∑ p ∈ P, holes p := by
    calc
      _ = ∑ p ∈ P, (2 * flag 2 p + 2 * flag 4 p) := by
        simp only [sum_add_distrib, ← mul_sum, flag, sum_boole, Nat.cast_id, B, H]
      _ ≤ _ := by
        apply sum_le_sum
        intro p _
        by_cases h₄ : 4 ≤ holes p <;> by_cases h₂ : 2 ≤ holes p <;>
          simp [flag, h₄, h₂] <;> omega
  have he : (∑ p ∈ P, edges p) + 6 * B.card ≤ 6 * (∑ p ∈ P, holes p) + 18 * H.card := by
    calc
      _ = ∑ p ∈ P, (edges p + 6 * flag 2 p) := by
        simp only [sum_add_distrib, ← mul_sum, flag, sum_boole, Nat.cast_id, B]
      _ ≤ ∑ p ∈ P, (6 * holes p + 18 * flag 4 p) := by
        apply sum_le_sum
        intro p hp
        by_cases h₄ : 4 ≤ holes p
        · have h₂ : 2 ≤ holes p := by omega
          have hd := hdeg p hp
          simp only [flag, if_pos h₄, if_pos h₂]
          omega
        · have hs := hsmall p hp (by omega)
          by_cases h₂ : 2 ≤ holes p <;> simp [flag, h₄, h₂] <;> omega
      _ = _ := by simp only [sum_add_distrib, ← mul_sum, flag, sum_boole, Nat.cast_id, H]
  change 4 ≤ B.card at hboundary
  omega

private theorem two_closed_patterns_card :
    ∀ p q, p ≠ q → 8 ≤ (closedPattern p ∪ closedPattern q).card := by decide

open scoped BigOperators in
/-- The fibre capacities force all eleven other patterns to be mixed when
the four-cube has exactly five occupied pure fibres. -/
theorem five_pure_forces_eleven_mixed (P M : Finset (Q 4)) (holes edges : Q 4 → ℕ)
    (hpure : P.card = 5) (hmixed : M.card ≤ 11) (hdis : Disjoint P M)
    (hnear : ∀ p ∈ P, ∀ i : Fin 4, flip p i ∈ M → 2 ≤ holes p)
    (hsize : 129 + (∑ p ∈ P, holes p) ≤ 6 * M.card + 80)
    (hedges : 215 ≤ 15 * M.card + (∑ p ∈ P, edges p))
    (hsmall : ∀ p ∈ P, holes p ≤ 3 → edges p ≤ 6 * (holes p - 1))
    (hdeg : ∀ p ∈ P, edges p ≤ 3 * (16 - holes p)) :
    M.card = 11 := by
  by_contra hne
  have hmin : 9 ≤ M.card := by omega
  have hcomp : (univ \ M).card + M.card = 16 := by
    rw [card_sdiff_add_card_eq_card (subset_univ M)]
    decide
  let D := P.filter (fun p => holes p < 2)
  have hball (p : Q 4) (hp : p ∈ D) : closedPattern p ⊆ univ \ M := by
    obtain ⟨hpP, hpH⟩ := mem_filter.mp hp
    intro q hq
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hqM
    rcases mem_insert.mp hq with rfl | hq
    · exact disjoint_left.mp hdis hpP hqM
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hq
      exact (Nat.not_lt_of_ge (hnear p hpP i hqM)) hpH
  have hdense : D.card ≤ 1 := by
    by_contra! h
    obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp h
    have hu := (two_closed_patterns_card p q hpq).trans
      (card_le_card (union_subset (hball p hp) (hball q hq)))
    omega
  have hpartition : (P.filter (fun p => 2 ≤ holes p)).card + D.card = P.card := by
    simpa only [D, not_le] using
      (card_filter_add_card_filter_not (s := P) (fun p => 2 ≤ holes p))
  have hbound := pure_edge_budget P holes edges (by omega) (by omega) hsmall hdeg
  omega

open scoped BigOperators in
private theorem freeEdges_eq_sum_directionEdges (S : Finset (Q 9)) (A : Finset (Fin 9))
    (b : Bool) :
    (freeEdges S (S.filter (fun x => parity x = b)) A).card = ∑ i ∈ A, directionEdges S i := by
  classical
  let E := freeEdges S (S.filter (fun x => parity x = b)) A
  have hmap (p : Q 9 × Fin 9) (hp : p ∈ E) : p.2 ∈ A :=
    (mem_product.mp (mem_filter.mp hp).1).2
  change E.card = _
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := A) hmap]
  apply sum_congr rfl
  intro i hi
  let P := (directionEndpoints S i).filter (fun x => parity x = b)
  let R := (directionEndpoints S i).filter (fun x => parity x ≠ b)
  have hPR : P.card = R.card := by
    apply card_bij' (fun x _ => flip x i) (fun x _ => flip x i)
    · intro x hx
      obtain ⟨hs, hb⟩ := mem_filter.mp hx
      obtain ⟨hxS, hiS⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hiS, by simpa using hxS⟩, ?_⟩
      rw [parity_flip, hb]
      cases b <;> decide
    · intro x hx
      obtain ⟨hs, hb⟩ := mem_filter.mp hx
      obtain ⟨hxS, hiS⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hiS, by simpa using hxS⟩, ?_⟩
      exact (parity_flip x i).trans (Bool.not_eq_iff.mpr hb)
    · intro x _
      exact BalancedCriticalSpectrum.flip_flip x i
    · intro x _
      exact BalancedCriticalSpectrum.flip_flip x i
  have hsum : P.card + R.card = 2 * directionEdges S i :=
    (card_filter_add_card_filter_not (fun x => parity x = b)).trans (endpoint_card_twice S i)
  have hcard : P.card = directionEdges S i := by omega
  let tag (x : Q 9) : Q 9 × Fin 9 := (x, i)
  have htag : P.image tag = E.filter (fun v => v.2 = i) := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      obtain ⟨hs, hb⟩ := mem_filter.mp hx
      obtain ⟨hxS, hiS⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hxS, hb⟩, hi⟩, hiS⟩, rfl⟩
    · rintro hv
      obtain ⟨he, hq⟩ := mem_filter.mp hv
      obtain ⟨hp, hx⟩ := mem_filter.mp he
      obtain ⟨hl, _⟩ := mem_product.mp hp
      obtain ⟨hs, hb⟩ := mem_filter.mp hl
      refine mem_image.mpr ⟨v.1, mem_filter.mpr ⟨mem_filter.mpr ⟨hs, ?_⟩, hb⟩, ?_⟩
      · exact hq ▸ hx
      · exact Prod.ext rfl hq.symm
  rw [← htag, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hcard]

open scoped BigOperators in
/-- Opposite parity shores of a balanced cube support have a crossing-count
bound on any chosen family of directions. -/
theorem parity_cut_edge_square_le (L R : Finset (Q 9)) (b : Bool) (A : Finset (Fin 9))
    (hl : ∀ x ∈ L, parity x = b) (hr : ∀ x ∈ R, parity x = !b)
    (hbal : BalancedCriticalSpectrum.IsBalanced (L ∪ R)) :
    (∑ i ∈ A, (directedPairCount L R i : ℝ)) ^ 2 ≤
      (A.card : ℝ) * ((L.card : ℝ) * R.card) := by
  classical
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · have hd : Disjoint L R := disjoint_left.mpr (by
        intro x hxl hxr
        have h := (hl x hxl).symm.trans (hr x hxr)
        cases b <;> simp at h)
      have hzero (S : Finset (Q 9)) (c : Bool)
          (hS : ∀ x ∈ S, parity x = c) (i : Fin 9) : directedPairCount S S i = 0 := by
        apply card_eq_zero.mpr
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨x, hx⟩
        obtain ⟨hs, hf⟩ := mem_filter.mp hx
        have h := hS _ hf
        rw [parity_flip, hS _ hs] at h
        cases c <;> simp at h
      let n : ℝ := L.card
      let q : ℝ := R.card
      have hn : 0 < n := by
        change (0 : ℝ) < (L.card : ℝ)
        exact_mod_cast card_pos.mpr hL
      have hq : 0 < q := by
        change (0 : ℝ) < (R.card : ℝ)
        exact_mod_cast card_pos.mpr hR
      let s := Real.sqrt q
      let t := Real.sqrt n
      have hs : s ^ 2 = q := Real.sq_sqrt hq.le
      have ht : t ^ 2 = n := Real.sq_sqrt hn.le
      have he := cut_direction_energy L R hd hbal s t
      simp only [hzero L b hl, hzero R (!b) hr, Nat.cast_zero, zero_mul, zero_add, hs, ht] at he
      have hrewrite (i : Fin 9) :
          (2 * (directedPairCount L R i : ℝ) * s * t) ^ 2 =
            (4 * (n * q)) * (directedPairCount L R i : ℝ) ^ 2 := by
        calc
          _ = 4 * (t ^ 2 * s ^ 2) * (directedPairCount L R i : ℝ) ^ 2 := by ring
          _ = _ := by rw [hs, ht]
      rw [sum_congr rfl (fun i _ => hrewrite i), ← mul_sum] at he
      have hsum : (∑ i : Fin 9, (directedPairCount L R i : ℝ) ^ 2) ≤ n * q := by
        apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 * (n * q) by positivity)
        calc
          _ ≤ (n * q + q * n) ^ 2 := he
          _ = _ := by ring
      have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun i _ _ => sq_nonneg (directedPairCount L R i : ℝ))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ))
        (fun i => (directedPairCount L R i : ℝ))
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left (hsub.trans hsum) (by positivity))
    · simp [not_nonempty_iff_eq_empty.mp hR, directedPairCount]
  · simp [not_nonempty_iff_eq_empty.mp hL, directedPairCount]

open Classical in
open scoped BigOperators in
/-- In a five-axis fibre, the squared number of selected free edges is
bounded by the selected parity size and its number of holes. -/
theorem five_axis_hole_energy (S : Finset (Q 9)) (A : Finset (Fin 9)) (hA : A.card = 5)
    (z : Q 9) (b : Bool) (hbal : BalancedCriticalSpectrum.IsBalanced S) :
    let L := (restrictToFibre S A z).filter (fun x => parity x = b)
    let H := (restrictToFibre univ A z).filter (fun x => parity x = b ∧ x ∉ S)
    let E := (freeEdges S L A).card
    E ^ 2 ≤ 5 * (L.card * (H.card + E / 5)) := by
  intro L H E
  let R := (restrictToFibre S A z).filter (fun x => parity x = !b)
  have hm {T : Finset (Q 9)} {x : Q 9} {p : Bool}
      (h : x ∈ (restrictToFibre T A z).filter (fun v => parity v = p)) :
      x ∈ T ∧ sameFibre A z x ∧ parity x = p :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp (mem_filter.mp h).1).2,
      (mem_filter.mp h).2⟩
  have hflip {x : Q 9} {i : Fin 9} (hx : sameFibre A z x) (hi : i ∈ A) :
      sameFibre A z (flip x i) :=
    fun j hj => (flip_same_fibre hi j hj).trans (hx j hj)
  have hE : E = ∑ i ∈ A, directedPairCount L R i := by
    let edges := freeEdges S L A
    change edges.card = _
    have hmap (p : Q 9 × Fin 9) (hp : p ∈ edges) : p.2 ∈ A :=
      (mem_product.mp (mem_filter.mp hp).1).2
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := A) hmap]
    apply sum_congr rfl
    intro i hi
    unfold directedPairCount
    apply card_bij (fun p _ => p.1)
    · intro p hp
      obtain ⟨he, hpi⟩ := mem_filter.mp hp
      obtain ⟨ha, hs⟩ := mem_filter.mp he
      have hx := (mem_product.mp ha).1
      obtain ⟨_, hxf, hxb⟩ := hm hx
      have hf : flip p.1 i ∈ S := hpi ▸ hs
      exact mem_filter.mpr ⟨hx, mem_filter.mpr
        ⟨mem_filter.mpr ⟨hf, hflip hxf hi⟩, (parity_flip p.1 i).trans (congrArg Bool.not hxb)⟩⟩
    · intro p hp q hq he
      exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    · intro x hx
      obtain ⟨hxL, hxR⟩ := mem_filter.mp hx
      exact ⟨(x, i), mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hxL, hi⟩, (hm hxR).1⟩, rfl⟩, rfl⟩
  have hsplit (i : Fin 9) (hi : i ∈ A) :
      directedPairCount R L i + directedPairCount R H i = R.card := by
    have he : R.filter (fun x => flip x i ∉ L) = R.filter (fun x => flip x i ∈ H) := by
      ext x
      simp only [mem_filter]
      apply and_congr_right
      intro hx
      obtain ⟨_, hxf, hxb⟩ := hm hx
      have hf := hflip hxf hi
      have hb : parity (flip x i) = b := by rw [parity_flip, hxb, Bool.not_not]
      have hs : flip x i ∈ L ↔ flip x i ∈ S := by
        constructor
        · exact fun h => (hm h).1
        · exact fun h => mem_filter.mpr ⟨mem_filter.mpr ⟨h, hf⟩, hb⟩
      rw [hs]
      change _ ↔ BalancedCriticalSpectrum.flip x i ∈ (restrictToFibre univ A z).filter _
      simp [restrictToFibre, hf, hb]
    unfold directedPairCount
    rw [← he]
    exact card_filter_add_card_filter_not _
  have hsum : E + (∑ i ∈ A, directedPairCount R H i) = 5 * R.card := by
    rw [hE, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ A, R.card := sum_congr rfl fun i hi => by
        rw [directedPairCount_symm L R]
        exact hsplit i hi
      _ = _ := by simp [hA]
  have hholes : (∑ i ∈ A, directedPairCount R H i) ≤ 5 * H.card := by
    calc
      _ ≤ ∑ _ ∈ A, H.card := sum_le_sum fun i _ => by
        rw [directedPairCount_symm R H]
        exact card_le_card (filter_subset _ _)
      _ = _ := by simp [hA]
  have hq : R.card ≤ H.card + E / 5 := by omega
  have hb : BalancedCriticalSpectrum.IsBalanced (L ∪ R) := by
    obtain ⟨σ, hσ⟩ := hbal
    have hsub (x : Q 9) (hx : x ∈ L ∪ R) : x ∈ S :=
      (mem_union.mp hx).elim (fun h => (hm h).1) (fun h => (hm h).1)
    exact ⟨σ, ⟨fun x hx => hσ.1 x (hsub x hx),
      fun x hx y hy he => hσ.2 x (hsub x hx) y (hsub y hy) he⟩⟩
  have he := parity_cut_edge_square_le L R b A (fun x hx => (hm hx).2.2)
    (fun x hx => (hm hx).2.2) hb
  rw [hA] at he
  have hnat : E ^ 2 ≤ 5 * (L.card * R.card) := by
    rw [hE]
    exact_mod_cast he
  exact hnat.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq))

private theorem middle_hole_energy_bound :
    ∀ (h : Fin 7) (v : Fin 49), 4 ≤ h.val →
      v.val ^ 2 ≤ 5 * ((16 - h.val) * (h.val + v.val / 5)) →
      v.val ≤ 5 * h.val + 1 ∧ (h.val = 6 → v.val ≤ 22) := by decide

open Classical in
/-- The signed hole bound and subcubic degree bound give a linear free-edge
bound, with a sharper value at six holes. -/
theorem five_axis_hole_linear_bound (S : Finset (Q 9)) (e : Fin 5 ↪ Fin 9)
    {i : Fin 9} (hi : i ∉ univ.map e) (z : Q 9) (b : Bool)
    (hbal : BalancedCriticalSpectrum.IsBalanced S)
    (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3) :
    let A := univ.map e
    let L := (restrictToFibre S A z).filter (fun x => parity x = b)
    let H := (restrictToFibre univ A z).filter (fun x => parity x = b ∧ x ∉ S)
    let E := (freeEdges S L A).card
    E ≤ 5 * H.card + 1 ∧ (H.card = 6 → E ≤ 22) := by
  intro A L H E
  let F := (restrictToFibre univ A z).filter (fun x => parity x = b)
  have hF : F.card ≤ 16 := by
    have h := Q9InactiveContactFibre.adjacent_fibre_capacity (C := ∅) (D := univ) b
      (flip z i) e hi ∅ (empty_subset _) (by simp)
    simpa [F, A] using h
  have hselected : F.filter (fun x => x ∈ S) = L := by
    ext x
    simp only [F, L, restrictToFibre, mem_filter, mem_univ, true_and]
    tauto
  have hholes : F.filter (fun x => x ∉ S) = H := by
    ext x
    simp [F, H, restrictToFibre, and_assoc]
  have hc := card_filter_add_card_filter_not (s := F) (fun x => x ∈ S)
  rw [hselected, hholes] at hc
  have hdegree : E ≤ 3 * L.card :=
    freeEdges_le_degree_sum (fun x hx => hdeg x (mem_filter.mp (mem_filter.mp hx).1).1)
  have hA : A.card = 5 := by simp [A]
  by_cases hsmall : H.card ≤ 3
  · have hs := few_holes_bound_freeEdges S A hA z b hdeg hsmall
    change E ≤ 6 * (H.card - 1) at hs
    omega
  by_cases hlarge : 7 ≤ H.card
  · omega
  have hL : L.card ≤ 16 - H.card := by omega
  have hspec := five_axis_hole_energy S A hA z b hbal
  change E ^ 2 ≤ 5 * (L.card * (H.card + E / 5)) at hspec
  have hspec' := hspec.trans
    (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right (H.card + E / 5) hL))
  have hh : 4 ≤ H.card := by omega
  exact middle_hole_energy_bound ⟨H.card, by omega⟩ ⟨E, by omega⟩ hh hspec'

open Classical in
/-- The exact hole count in the parity fibre facing the other component
gives both the linear edge bound and the sharper caps at two and five holes. -/
theorem adjacent_fibre_exposed_edge_capacity {C D : Finset (Q 9)} (b : Bool) {x : Q 9}
    (hx : x ∈ C) (hp : parity x = b)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, 2 ≤ hammingDist u v)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9}
    (hi : i ∉ univ.map e) (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hbal : BalancedCriticalSpectrum.IsBalanced D)
    (hdeg : ∀ v ∈ D, (directions D v).card ≤ 3) :
    let y := flip x i
    let A := univ.map e
    let L := (restrictToFibre D A y).filter (fun v => parity v = b)
    let H := (restrictToFibre univ A y).filter (fun v => parity v = b ∧ v ∉ D)
    let E := (freeEdges D L A).card
    H.card = 16 - L.card ∧ E + 6 ≤ 5 * H.card ∧
      E ≤ (if H.card = 2 then 3 else if H.card = 5 then 16
        else min (5 * H.card - 6) (3 * (16 - H.card))) := by
  intro y A L H E
  let F := (restrictToFibre univ A y).filter (fun v => parity v = b)
  have hF : F.card = 16 := five_axis_parity_fibre_card e y b
  have hL : F.filter (fun v => v ∈ D) = L := by
    ext v
    simp [F, L, restrictToFibre, and_comm, and_assoc]
  have hH : F.filter (fun v => v ∉ D) = H := by
    ext v
    simp [F, H, restrictToFibre, and_assoc]
  have hsplit := card_filter_add_card_filter_not (s := F) (fun v => v ∈ D)
  rw [hL, hH, hF] at hsplit
  have hdegree : E ≤ 3 * L.card :=
    freeEdges_le_degree_sum (fun v hv => hdeg v (mem_filter.mp (mem_filter.mp hv).1).1)
  have hgrade : E ≤ 3 * (16 - H.card) := by omega
  refine ⟨by omega, ?_⟩
  by_cases h2 : H.card = 2
  · have hne (l : Fin 9) (hl : l ∈ A) : i ≠ l := fun he => hi (he.symm ▸ hl)
    obtain ⟨hy, hpar, hjD, hkD⟩ :=
      Q9InactiveContactFibre.adjacent_fibre_missing_centre b hx hp hsep
        (hne j hj) (hne k hk) hmj hmk
    have hmiss : 2 ≤ (A.filter (fun l => flip y l ∉ D)).card :=
      one_lt_card_iff.mpr ⟨j, k, mem_filter.mpr ⟨hj, hjD⟩, mem_filter.mpr ⟨hk, hkD⟩, hjk⟩
    have hb := few_holes_bound_with_missing_centres D A (by simp [A]) y b hdeg {y}
      (by simpa using hy) (by simpa using
        (And.intro (show sameFibre A y y from fun _ _ => rfl) (And.intro hpar hmiss)))
      (show H.card ≤ 3 by omega)
    change E + 3 * ({y} : Finset (Q 9)).card ≤ 6 * (H.card - 1) at hb
    simp only [card_singleton, mul_one] at hb
    simp only [if_pos h2]
    omega
  by_cases h5 : H.card = 5
  · have hb := Q9FiveAxisExcessCycles.adjacent_fibre_four_five_hole_capacity
      b hx hp hsep e hi hj hk hjk hmj hmk hbal hdeg (Or.inr h5)
    exact ⟨hb.1, by simpa only [if_neg h2, if_pos h5] using hb.2 h5⟩
  have hlinear : E + 6 ≤ 5 * H.card := by
    by_cases hs : H.card ≤ 3
    · exact adjacent_fibre_small_hole_edge_capacity b hx hp hsep A (by simp [A])
        hi hj hk hjk hmj hmk hdeg hs
    by_cases h4 : H.card = 4
    · exact (Q9FiveAxisExcessCycles.adjacent_fibre_four_five_hole_capacity
        b hx hp hsep e hi hj hk hjk hmj hmk hbal hdeg (Or.inl h4)).1
    by_cases h6 : H.card = 6
    · have hb := (five_axis_hole_linear_bound D e hi y b hbal hdeg).2 h6
      change E ≤ 22 at hb
      omega
    omega
  refine ⟨hlinear, ?_⟩
  rw [if_neg h2, if_neg h5]
  exact le_min (by omega) hgrade

open Classical in
/-- An occupied neighbouring fibre of the other component and two forbidden
parity corrections lower the free-edge budget by six below five times the
number of holes. -/
theorem adjacent_fibre_hole_edge_capacity {C D : Finset (Q 9)} (b : Bool) {x : Q 9}
    (hx : x ∈ C) (hp : parity x = b)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, 2 ≤ hammingDist u v)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9}
    (hi : i ∉ univ.map e) (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hbal : BalancedCriticalSpectrum.IsBalanced D)
    (hdeg : ∀ v ∈ D, (directions D v).card ≤ 3) :
    let y := flip x i
    let A := univ.map e
    let L := (restrictToFibre D A y).filter (fun v => parity v = b)
    let H := (restrictToFibre univ A y).filter (fun v => parity v = b ∧ v ∉ D)
    (freeEdges D L A).card + 6 ≤ 5 * H.card :=
  (adjacent_fibre_exposed_edge_capacity b hx hp hsep e hi hj hk hjk hmj hmk hbal hdeg).2.1

open private five_axis_cross_distance from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre

open Classical in
private theorem mixed_bank_in_free_neighbourhood {C D : Finset (Q 9)} (b : Bool)
    (z : Q 9) (e : Fin 5 ↪ Fin 9)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e) :
    let A := univ.map e
    let L := (restrictToFibre C A z).filter (fun x => parity x = b)
    ((restrictToFibre D A z).filter (fun x => parity x = b)).Nonempty →
      ∃ t, sameFibre A z t ∧ ∀ y ∈ L, ∃ l ∈ A, y = flip t l := by
  intro A L hD
  obtain ⟨x, hx⟩ := hD
  obtain ⟨hxF, hxb⟩ := mem_filter.mp hx
  obtain ⟨hxD, hxF⟩ := mem_filter.mp hxF
  let t : Q 9 := fun l => if l ∈ A then !x l else x l
  have hnear (y : Q 9) (hy : y ∈ L) : ∃ l ∈ A, y = flip t l := by
    obtain ⟨hyF, hyb⟩ := mem_filter.mp hy
    obtain ⟨hyC, hyF⟩ := mem_filter.mp hyF
    have hA : A.card = 5 := by simp [A]
    have hd := five_axis_cross_distance b z A hA hsep hmask hyC hxD hyb hxb hyF hxF
    rw [hammingDist_comm] at hd
    change (univ.filter (fun l => x l ≠ y l)).card = 4 at hd
    let same := A.filter (fun l => x l = y l)
    have hdiff : A.filter (fun l => x l ≠ y l) = univ.filter (fun l => x l ≠ y l) := by
      ext l
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hn
      by_contra hl
      exact hn ((hxF l hl).trans (hyF l hl).symm)
    have hcount := card_filter_add_card_filter_not (s := A) (fun l => x l = y l)
    rw [hdiff, hd, hA] at hcount
    obtain ⟨l, hl⟩ := card_eq_one.mp (show same.card = 1 by dsimp [same]; omega)
    obtain ⟨hlA, hlxy⟩ := mem_filter.mp (show l ∈ same by simp [hl])
    refine ⟨l, hlA, ?_⟩
    funext q
    by_cases he : q = l
    · subst q
      simpa [t, hlA] using hlxy.symm
    · by_cases hq : q ∈ A
      · have hdxy : x q ≠ y q := by
          intro h
          exact he (mem_singleton.mp (hl ▸ mem_filter.mpr ⟨hq, h⟩))
        simpa [t, BalancedCriticalSpectrum.flip, he, hq] using
          (Bool.eq_not_of_ne (Ne.symm hdxy))
      · simpa [t, BalancedCriticalSpectrum.flip, he, hq] using
          (hyF q hq).trans (hxF q hq).symm
  refine ⟨t, ?_, hnear⟩
  intro l hl
  simpa [t, hl] using hxF l hl

open Classical in
/-- A bank in a mixed fibre lies among the free neighbours of the antipode
of an opposite-bank point. Its two forbidden translations intersect in at
most two points, so they exclude at least twice its size minus two. -/
theorem adjacent_fibre_majority_hole_capacity {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9} (hi : i ∉ univ.map e)
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e) :
    let A := univ.map e
    let L := (restrictToFibre C A z).filter (fun x => parity x = b)
    let R := (restrictToFibre D A (flip z i)).filter (fun x => parity x = b)
    ((restrictToFibre D A z).filter (fun x => parity x = b)).Nonempty →
      2 * L.card + R.card ≤ 18 := by
  intro A L R hD
  obtain ⟨t, _, hnear⟩ := mixed_bank_in_free_neighbourhood b z e hsep hmask hD
  let tau (l : Fin 9) (y : Q 9) := flip (flip y i) l
  let move (l : Fin 9) := L.image (tau l)
  have invol (a : Fin 9) : Function.Involutive (fun y : Q 9 => flip y a) :=
    fun _ => BalancedCriticalSpectrum.flip_flip _ _
  have hcard (l : Fin 9) : (move l).card = L.card :=
    card_image_of_injective _ ((invol l).injective.comp (invol i).injective)
  let g := cubeFinsetEquiv 9
  have hmaps {l : Fin 9} {y : Q 9} (hy : y ∈ move l) : g y ∈ neighbors (g (tau l t)) := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    obtain ⟨a, _, rfl⟩ := hnear u hu
    have he : tau l (flip t a) = flip (tau l t) a := by
      dsimp [tau]
      rw [BalancedCubeGirth.flip_comm t a i, BalancedCubeGirth.flip_comm (flip t i) a l]
    rw [he]
    exact mem_image.mpr ⟨a, mem_univ _, (cubeFinsetEquiv_flip _ _).symm⟩
  have hjk' : g (tau j t) ≠ g (tau k t) :=
    fun he => hjk (flip_injective (flip t i) (g.injective he))
  have hsub : ((move j ∩ move k).map g.toEmbedding) ⊆
      neighbors (g (tau j t)) ∩ neighbors (g (tau k t)) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact mem_inter.mpr ⟨hmaps (mem_inter.mp hy).1, hmaps (mem_inter.mp hy).2⟩
  have hinter := (card_le_card hsub).trans (common_neighbors_card_le_two hjk')
  rw [card_map] at hinter
  have hsum := card_union_add_card_inter (move j) (move k)
  rw [hcard, hcard] at hsum
  have hB : ({j, k} : Finset (Fin 9)) ⊆ A := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption
  have hm (l : Fin 9) (hl : l ∈ ({j, k} : Finset (Fin 9))) :
      ({i, l} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 := by
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption
  have hb := Q9InactiveContactFibre.adjacent_fibre_capacity b z e hi {j, k} hB hm
  change (({j, k} : Finset (Fin 9)).biUnion move).card + R.card ≤ 16 at hb
  rw [biUnion_insert, singleton_biUnion] at hb
  omega

open Classical in
/-- A bank of size five in a mixed fibre forces an additional edge deficit on
an adjacent pure fibre of the opposite component. -/
theorem adjacent_fibre_five_point_edge_deficit {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9} (hi : i ∉ univ.map e)
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hbal : BalancedCriticalSpectrum.IsBalanced D)
    (hdeg : ∀ x ∈ D, (directions D x).card ≤ 3) :
    let A := univ.map e
    let L := (restrictToFibre C A z).filter (fun x => parity x = b)
    let R := (restrictToFibre D A (flip z i)).filter (fun x => parity x = b)
    ((restrictToFibre D A z).filter (fun x => parity x = b)).Nonempty →
      L.card = 5 → (freeEdges D R A).card + 27 ≤ 5 * (16 - R.card) := by
  intro A L R hD hL
  obtain ⟨t, ht, hnear⟩ := mixed_bank_in_free_neighbourhood b z e hsep hmask hD
  have hA : A.card = 5 := by simp [A]
  have himage : L = A.image (flip t) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨l, hl, rfl⟩ := hnear x hx
      exact mem_image_of_mem _ hl
    · rw [card_image_of_injective _ (flip_injective t), hA, hL]
  have hmem (l : Fin 9) (hl : l ∈ A) : flip t l ∈ L :=
    himage ▸ mem_image_of_mem _ hl
  have hpar : parity (flip t i) = b := by
    have h := (mem_filter.mp (hmem j hj)).2
    rwa [parity_flip] at h ⊢
  have hsepAxis (l : Fin 9) (hl : l ∈ A) : i ≠ l := by
    intro he
    exact hi (he.symm ▸ hl)
  have hban (l : Fin 9) (hl : l ∈ A) :
      flip (flip t i) l ∉ D ∧
        flip (flip (flip t i) l) j ∉ D ∧
        flip (flip (flip t i) l) k ∉ D := by
    have hx := hmem l hl
    have h := Q9InactiveContactFibre.adjacent_fibre_missing_centre b
      (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2 hsep
      (hsepAxis j hj) (hsepAxis k hk) hmj hmk
    rw [BalancedCubeGirth.flip_comm t l i] at h
    exact ⟨h.1, h.2.2⟩
  have hF (l : Fin 9) (hl : l ∉ A) : flip t i l = flip z i l := by
    by_cases he : l = i
    · subst l
      simp [ht i hi]
    · simp [BalancedCriticalSpectrum.flip, he, ht l hl]
  have hrestr : restrictToFibre D A (flip t i) = restrictToFibre D A (flip z i) := by
    ext v
    simp only [restrictToFibre, mem_filter, sameFibre]
    apply and_congr_right'
    exact ⟨fun hv l hl => (hv l hl).trans (hF l hl),
      fun hv l hl => (hv l hl).trans (hF l hl).symm⟩
  have h := Q9FiveAxisExcessCycles.missing_five_neighbours_edge_deficit D e (flip t i)
    hj hk hjk hbal hdeg hban
  change (freeEdges D ((restrictToFibre D A (BalancedCriticalSpectrum.flip t i)).filter _) A).card + 27 ≤
    5 * (16 - ((restrictToFibre D A (BalancedCriticalSpectrum.flip t i)).filter _).card) at h
  rw [hrestr, hpar] at h
  exact h

open scoped BigOperators in
private theorem pure_edge_capacity_sum (P M : Finset (Q 4)) (holes edges : Q 4 → ℕ)
    (hline : ∀ p ∈ P, edges p ≤ 5 * holes p + 1)
    (hboundary : ∀ p ∈ P, (∃ i : Fin 4, flip p i ∈ M) → edges p + 6 ≤ 5 * holes p) :
    (∑ p ∈ P, edges p) + 7 * (P.filter (fun p => ∃ i : Fin 4, flip p i ∈ M)).card ≤
      5 * (∑ p ∈ P, holes p) + P.card := by
  classical
  let boundary (p : Q 4) : ℕ := if ∃ i : Fin 4, flip p i ∈ M then 1 else 0
  calc
    _ = ∑ p ∈ P, (edges p + 7 * boundary p) := by
      simp only [sum_add_distrib, ← mul_sum, boundary, sum_boole, Nat.cast_id]
    _ ≤ ∑ p ∈ P, (5 * holes p + 1) := by
      apply sum_le_sum
      intro p hp
      by_cases hm : ∃ i : Fin 4, flip p i ∈ M
      · have h := hboundary p hp hm
        simp only [boundary, if_pos hm]
        omega
      · simpa [boundary, hm] using hline p hp
    _ = _ := by simp [sum_add_distrib, ← mul_sum]

private theorem at_most_one_pure_interior (P M : Finset (Q 4)) (hdis : Disjoint P M)
    (hm : 9 ≤ M.card) :
    (P.filter (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M)).card ≤ 1 := by
  classical
  let I := P.filter (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M)
  change I.card ≤ 1
  by_contra! h
  obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp h
  have hsub (z : Q 4) (hz : z ∈ I) : closedPattern z ⊆ univ \ M := by
    obtain ⟨hzP, hzM⟩ := mem_filter.mp hz
    intro u hu
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hM
    rcases mem_insert.mp hu with rfl | hu
    · exact disjoint_left.mp hdis hzP hM
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      exact hzM ⟨i, hM⟩
  have hu := (two_closed_patterns_card p q hpq).trans
    (card_le_card (union_subset (hsub p hp) (hsub q hq)))
  have htotal : (univ \ M).card + M.card = 16 := by
    rw [card_sdiff_add_card_eq_card (subset_univ M)]
    decide
  omega

open scoped BigOperators in
/-- At least nine mixed fibres leave at most one pure interior. The free
edge requirement then bounds the total deficits of the mixed fibres. -/
theorem mixed_fibre_deficit_capacity (P M : Finset (Q 4)) (holes edges : Q 4 → ℕ)
    (hm : 9 ≤ M.card) (hdis : Disjoint P M) (deficit loss : ℕ)
    (hoccupancy : 129 + deficit + (∑ p ∈ P, holes p) ≤ 6 * M.card + 16 * P.card)
    (hedges : 215 + loss ≤ 15 * M.card + (∑ p ∈ P, edges p))
    (hline : ∀ p ∈ P, edges p ≤ 5 * holes p + 1)
    (hboundary : ∀ p ∈ P, (∃ i : Fin 4, flip p i ∈ M) → edges p + 6 ≤ 5 * holes p) :
    853 + 5 * deficit + loss ≤ 74 * P.card + 45 * M.card := by
  classical
  have hcap := pure_edge_capacity_sum P M holes edges hline hboundary
  have hi := at_most_one_pure_interior P M hdis hm
  have hsplit := card_filter_add_card_filter_not (s := P) (fun p => ∃ i : Fin 4, flip p i ∈ M)
  omega

open scoped BigOperators in
/-- With six pure fibres, the linear free-edge bounds force ten mixed
fibres and constrain the sum of their occupancy and edge deficits. -/
theorem six_pure_fibre_capacity (P M : Finset (Q 4)) (holes edges : Q 4 → ℕ)
    (hp : P.card = 6) (hdis : Disjoint P M) (deficit loss : ℕ)
    (hoccupancy : 129 + deficit + (∑ p ∈ P, holes p) ≤ 6 * M.card + 96)
    (hedges : 215 + loss ≤ 15 * M.card + (∑ p ∈ P, edges p))
    (hline : ∀ p ∈ P, edges p ≤ 5 * holes p + 1)
    (hboundary : ∀ p ∈ P, (∃ i : Fin 4, flip p i ∈ M) → edges p + 6 ≤ 5 * holes p) :
    M.card = 10 ∧ 5 * deficit + loss ≤ 41 := by
  classical
  have hsum : P.card + M.card ≤ 16 := by
    rw [← card_union_of_disjoint hdis]
    exact (card_le_univ _).trans (by decide)
  have hcap := pure_edge_capacity_sum P M holes edges hline hboundary
  have hm : 9 ≤ M.card := by omega
  have hs : 129 + deficit + (∑ p ∈ P, holes p) ≤ 6 * M.card + 16 * P.card := by
    rwa [hp]
  have hb := mixed_fibre_deficit_capacity P M holes edges hm hdis deficit loss hs hedges
    hline hboundary
  have hm10 : M.card = 10 := by omega
  exact ⟨hm10, by omega⟩

open scoped BigOperators in
private theorem mixed_fibre_deficit_with_large_bank_exposure
    (P M T : Finset (Q 4)) (holes edges : Q 4 → ℕ)
    (hm : 9 ≤ M.card) (hdis : Disjoint P M) (deficit loss : ℕ)
    (hoccupancy : 129 + deficit + (∑ p ∈ P, holes p) ≤ 6 * M.card + 16 * P.card)
    (hedges : 215 + loss ≤ 15 * M.card + (∑ p ∈ P, edges p))
    (hline : ∀ p ∈ P, edges p ≤ 5 * holes p + 1)
    (hboundary : ∀ p ∈ P, (∃ i : Fin 4, flip p i ∈ M) → edges p + 6 ≤ 5 * holes p)
    (hT : T ⊆ P.filter (fun p => ∃ i : Fin 4, flip p i ∈ M))
    (hstrong : ∀ p ∈ T, edges p + 27 ≤ 5 * holes p) :
    (853 + 5 * deficit + loss + 21 * T.card ≤ 74 * P.card + 45 * M.card) ∧
      (860 + 5 * deficit + loss + 21 * T.card ≤
        74 * P.card + 45 * M.card + 7 *
          (P.filter (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M)).card) := by
  classical
  let boundary := P.filter (fun p => ∃ i : Fin 4, flip p i ∈ M)
  have hT' : T ⊆ P := hT.trans (filter_subset _ _)
  let penalty (U : Finset (Q 4)) (p : Q 4) : ℕ := if p ∈ U then 1 else 0
  have hpen (U : Finset (Q 4)) (hU : U ⊆ P) : (∑ p ∈ P, penalty U p) = U.card := by
    simp only [penalty, sum_boole, Nat.cast_id]
    congr 1
    ext p
    exact ⟨fun hp => (mem_filter.mp hp).2, fun hp => mem_filter.mpr ⟨hU hp, hp⟩⟩
  have hsum :
      (∑ p ∈ P, edges p) + 7 * boundary.card + 21 * T.card ≤
      5 * (∑ p ∈ P, holes p) + P.card := by
    calc
      _ = ∑ p ∈ P, (edges p + 7 * penalty boundary p + 21 * penalty T p) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
          hpen boundary (filter_subset _ _), hpen T hT']
      _ ≤ ∑ p ∈ P, (5 * holes p + 1) := by
        apply sum_le_sum
        intro p hp
        by_cases ht : p ∈ T
        · have h := hstrong p ht
          have hb : p ∈ boundary := hT ht
          simp only [penalty, if_pos ht, if_pos hb]
          omega
        · by_cases hb : p ∈ boundary
          · have h := hboundary p hp (mem_filter.mp hb).2
            simp only [penalty, if_neg ht, if_pos hb]
            omega
          · simpa [penalty, ht, hb] using hline p hp
      _ = _ := by simp [sum_add_distrib, ← mul_sum]
  have hi := at_most_one_pure_interior P M hdis hm
  have hsplit := card_filter_add_card_filter_not (s := P) (fun p => ∃ i : Fin 4, flip p i ∈ M)
  change boundary.card + _ = P.card at hsplit
  exact ⟨by omega, by omega⟩

#print axioms mixed_fibre_deficit_capacity
#print axioms six_pure_fibre_capacity
#print axioms adjacent_fibre_hole_edge_capacity
#print axioms adjacent_fibre_small_hole_edge_capacity
#print axioms few_holes_bound_freeEdges
#print axioms pure_edge_budget
#print axioms parity_cut_edge_square_le
#print axioms five_axis_hole_energy
#print axioms five_axis_hole_linear_bound
#print axioms five_pure_forces_eleven_mixed

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
