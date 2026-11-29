/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SaturatedPureFibre
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Two common-neighbour bounds restrict the chosen shore of a seventeen-point fibre. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SaturatedPureFibre

open Finset
open scoped BigOperators symmDiff
open BalancedCriticalSpectrum (Q flip flip_adj)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (sameFibre freeEdges)
open Q9FibreTransverseDegree (parityBank)
open CoordinateHalves.BinaryCubeKernelSupport (cubeFinsetEquiv cubeFinsetEquiv_flip)
open HuangThreeColumnIntegrality (neighbors common_neighbors_card_le_two)
open private mem_parityBank freeEdges_card_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

open Classical in
/-- A saturated subcubic five-axis fibre has at most thirteen chosen vertices.
For an exposed bank, the free-edge penalty rules out thirteen as well. -/
theorem chosen_card_le_of_total_seventeen (S : Finset (Q 9)) (b : Bool)
    (z : Q 9) (e : Fin 5 ↪ Fin 9) (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3) :
    let A := univ.map e
    let L := parityBank S A z b
    let R := parityBank S A z (!b)
    L.card + R.card = 17 →
    L.card ≤ 13 ∧ ((freeEdges S L A).card + 6 ≤ 5 * (16 - L.card) → L.card ≤ 12) := by
  intro A L R htotal
  let H := (parityBank univ A z b).filter (fun x => x ∉ S)
  have hA : A.card = 5 := by simp [A]
  have hHL : H.card + L.card = 16 := by
    have he : (parityBank univ A z b).filter (fun x => x ∈ S) = L := by
      ext x
      simp only [L, mem_filter, mem_parityBank, mem_univ, true_and]
      tauto
    have h := card_filter_add_card_filter_not (s := parityBank univ A z b) (fun x => x ∈ S)
    have hslots : (parityBank univ A z b).card = 16 :=
      five_axis_parity_fibre_card e z b
    rw [he, hslots] at h
    exact (Nat.add_comm _ _).trans h
  let K (y : Q 9) := A.filter (fun i => flip y i ∉ S)
  let G (y : Q 9) := A.filter (fun i => flip y i ∈ S)
  have hpart (y : Q 9) : (G y).card + (K y).card = 5 := by
    rw [← hA]
    exact card_filter_add_card_filter_not _
  have htwo (y : Q 9) (hy : y ∈ R) : 2 ≤ (K y).card := by
    have hsub : G y ⊆ directions S y := fun i hi =>
      (mem_directions S y i).mpr (mem_filter.mp hi).2
    have hmax := (card_le_card hsub).trans (hdeg y (mem_parityBank.mp hy).1)
    have h := hpart y
    omega
  let enc := cubeFinsetEquiv 9
  let N (y : Q 9) := (K y).image (fun i => enc (flip y i))
  have hNC (y : Q 9) : (N y).card = (K y).card :=
    card_image_of_injective _ (enc.injective.comp (flip_injective y))
  have hNS (y : Q 9) (hy : y ∈ R) : N y ⊆ H.map enc.toEmbedding := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨hiA, hiS⟩ := mem_filter.mp hi
    obtain ⟨_, hyf, hyp⟩ := mem_parityBank.mp hy
    refine mem_map.mpr ⟨_, mem_filter.mpr ⟨mem_parityBank.mpr ⟨mem_univ _, ?_, ?_⟩, hiS⟩, rfl⟩
    · exact fun j hj => (flip_same_fibre hiA j hj).trans (hyf j hj)
    · rw [parity_flip, hyp, Bool.not_not]
  have hNN (y : Q 9) : N y ⊆ neighbors (enc y) := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    apply mem_image.mpr
    exact ⟨i, mem_univ _, (cubeFinsetEquiv_flip y i).symm⟩
  have hKH (y : Q 9) (hy : y ∈ R) : (K y).card ≤ H.card := by
    have h := card_le_card (hNS y hy)
    rwa [hNC, card_map] at h
  have hpair {y w : Q 9} (hne : y ≠ w)
      (hy : H.map enc.toEmbedding ⊆ N y) (hw : H.map enc.toEmbedding ⊆ N w) :
      H.card ≤ 2 := by
    have hsub : H.map enc.toEmbedding ⊆ neighbors (enc y) ∩ neighbors (enc w) :=
      fun a ha => mem_inter.mpr ⟨hNN y (hy ha), hNN w (hw ha)⟩
    have h := (card_le_card hsub).trans (common_neighbors_card_le_two (enc.injective.ne hne))
    rwa [card_map] at h
  have h13 : L.card ≤ 13 := by
    by_contra! hh
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < R.card by omega)
    have hv := htwo y hy
    have hbound := hKH y hy
    have hH : H.card = 2 := by omega
    have hn (u : Q 9) (hu : u ∈ R) : N u = H.map enc.toEmbedding := by
      apply eq_of_subset_of_card_le (hNS u hu)
      rw [hNC, card_map, hH]
      exact htwo u hu
    obtain ⟨x, x', hxx, hH'⟩ := card_eq_two.mp hH
    have hsub' : R.map enc.toEmbedding ⊆ neighbors (enc x) ∩ neighbors (enc x') := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
      have hx : enc x ∈ N u := by rw [hn u hu, hH']; simp
      have hx' : enc x' ∈ N u := by rw [hn u hu, hH']; simp
      have hs (v : Q 9) (hv : enc v ∈ N u) : enc u ∈ neighbors (enc v) := by
        obtain ⟨i, _, he⟩ := mem_image.mp hv
        have eq : flip u i = v := enc.injective he
        rw [← eq]
        apply mem_image.mpr
        refine ⟨i, mem_univ _, ?_⟩
        change enc (flip u i) ∆ {i} = enc u
        rw [← cubeFinsetEquiv_flip, BalancedCriticalSpectrum.flip_flip]
      exact mem_inter.mpr ⟨hs x hx, hs x' hx'⟩
    have hr := (card_le_card hsub').trans (common_neighbors_card_le_two (enc.injective.ne hxx))
    rw [card_map] at hr
    omega
  refine ⟨h13, fun hedge => ?_⟩
  by_contra! hfail
  have hH : H.card = 3 := by omega
  have hR : R.card = 4 := by omega
  let big := R.filter (fun y => 3 ≤ (K y).card)
  have hbig : big.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy w hw
    obtain ⟨hyR, hyK⟩ := mem_filter.mp hy
    obtain ⟨hwR, hwK⟩ := mem_filter.mp hw
    by_contra hne
    have he (u : Q 9) (hu : u ∈ R) (hk : 3 ≤ (K u).card) : N u = H.map enc.toEmbedding := by
      apply eq_of_subset_of_card_le (hNS u hu)
      rwa [hNC, card_map, hH]
    have h := hpair hne (he y hyR hyK).ge (he w hwR hwK).ge
    omega
  have hsum : (∑ y ∈ R, (K y).card) ≤ 2 * R.card + 1 := by
    calc
      _ ≤ ∑ y ∈ R, (2 + if y ∈ big then 1 else 0 : ℕ) := by
        apply sum_le_sum
        intro y hy
        have h := hKH y hy
        by_cases hc : 3 ≤ (K y).card
        · have hm : y ∈ big := mem_filter.mpr ⟨hy, hc⟩
          simp only [if_pos hm]
          omega
        · have hm : y ∉ big := fun ha => hc (mem_filter.mp ha).2
          simp only [if_neg hm]
          omega
      _ = 2 * R.card + big.card := by
        have hfilter : R.filter (fun y => y ∈ big) = big := by
          ext y
          exact ⟨fun hy => (mem_filter.mp hy).2,
            fun hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, hy⟩⟩
        have hm : (∑ y ∈ R, if y ∈ big then (1 : ℕ) else 0) = big.card := by
          rw [sum_boole, hfilter]
          simp
        rw [sum_add_distrib, hm]
        simp [Nat.mul_comm]
      _ ≤ _ := by omega
  have hsumE : (∑ y ∈ R, (G y).card) = (freeEdges S L A).card := by
    rw [freeEdges_card_flip S S A z b]
    calc
      (∑ y ∈ R, (G y).card) = ∑ y ∈ R, ∑ i ∈ A, if flip y i ∈ S then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro y _
        simp only [G, card_eq_sum_ones, sum_filter]
      _ = (freeEdges S R A).card := by
        simp only [freeEdges, card_eq_sum_ones, sum_filter, product_eq_sprod, sum_product]
  have hparts : (∑ y ∈ R, (G y).card) + (∑ y ∈ R, (K y).card) = 5 * R.card := by
    rw [← sum_add_distrib]
    simp [hpart, Nat.mul_comm]
  rw [hsumE] at hparts
  omega

open Classical in
/-- A five-axis parity bank with fourteen points leaves two holes. Every point
of the opposite bank therefore contributes at least three free edges. -/
theorem three_mul_opposite_card_le_of_chosen_fourteen
    (S : Finset (Q 9)) (b : Bool) (z : Q 9) (e : Fin 5 ↪ Fin 9) :
    let A := univ.map e
    let L := parityBank S A z b
    let R := parityBank S A z (!b)
    L.card = 14 → 3 * R.card ≤ (freeEdges S L A).card := by
  intro A L R h14
  let F := parityBank univ A z b
  have hLF : L ⊆ F := by
    intro x hx
    obtain ⟨_, hf, hb⟩ := mem_parityBank.mp hx
    exact mem_parityBank.mpr ⟨mem_univ _, hf, hb⟩
  have hholes : (F \ L).card = 2 := by
    rw [card_sdiff_of_subset hLF, show F.card = 16 from five_axis_parity_fibre_card e z b, h14]
  have hlower (x : Q 9) (hx : x ∈ R) :
      3 ≤ (A.filter (fun i => flip x i ∈ S)).card := by
    obtain ⟨_, hxF, hxb⟩ := mem_parityBank.mp hx
    have hmiss : (A.filter (fun i => flip x i ∉ S)).card ≤ (F \ L).card := by
      apply card_le_card_of_injOn (flip x)
      · intro i hi
        obtain ⟨hiA, hiS⟩ := mem_filter.mp hi
        exact mem_sdiff.mpr ⟨mem_parityBank.mpr ⟨mem_univ _,
          fun l hl => (flip_same_fibre hiA l hl).trans (hxF l hl),
          by rw [parity_flip, hxb, Bool.not_not]⟩, fun h => hiS (mem_parityBank.mp h).1⟩
      · exact (flip_injective x).injOn
    have h := card_filter_add_card_filter_not (s := A) (fun i => flip x i ∈ S)
    rw [hholes] at hmiss
    rw [show A.card = 5 by simp [A]] at h
    omega
  rw [freeEdges_card_flip S S A z b]
  calc
    3 * R.card = ∑ _x ∈ R, (3 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ R, (A.filter (fun i => flip x i ∈ S)).card := sum_le_sum hlower
    _ = (freeEdges S R A).card := by
      simp only [freeEdges, card_eq_sum_ones, sum_filter, product_eq_sprod, sum_product]

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SaturatedPureFibre
