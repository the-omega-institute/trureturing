/- GID: D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.claim; result=D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.result; claim=D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.claim
   digest: A binary coloring of the 3 by 39 by 41 grid contains a monochromatic box. -/

module

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-! The width-39 case of Genkin, *Box-free colorings of three-dimensional grids*, v3,
Question 8.3 (DOI 10.5281/zenodo.24928303). -/

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.Hypergraphs.GenkinWidthThirtyNine

/-- A box-free binary coloring exists at the layer bound for width 39. -/
@[expose] public def claim : Prop :=
  ∃ color : Fin 3 × Fin 39 × Fin 41 → Bool,
    ¬ ∃ (r s : Fin 3) (v w : Fin 39) (i j : Fin 41) (b : Bool),
      r ≠ s ∧ v ≠ w ∧ i ≠ j ∧
        color (r, v, i) = b ∧ color (s, v, i) = b ∧
        color (r, w, i) = b ∧ color (s, w, i) = b ∧
        color (r, v, j) = b ∧ color (s, v, j) = b ∧
        color (r, w, j) = b ∧ color (s, w, j) = b

-- The cyclic pairs (0,1), (1,2), (2,0) index the three unordered row pairs.
private theorem exists_label (f : Fin 3 → Bool) :
    ∃ a : Fin 3 × Bool, f a.1 = a.2 ∧ f (a.1 + 1) = a.2 := by
  by_cases h01 : f 0 = f 1
  · exact ⟨(0, f 0), rfl, h01.symm⟩
  by_cases h12 : f 1 = f 2
  · exact ⟨(1, f 1), rfl, h12.symm⟩
  have h20 : f 2 = f 0 := by
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> simp_all
  exact ⟨(2, f 2), rfl, h20.symm⟩

private theorem pair_bound {d : ℕ} (hd : d ≤ 39) :
    6 * d ≤ d.choose 2 + 21 ∧
      (6 * d = d.choose 2 + 21 → d = 6 ∨ d = 7) := by
  have h : ∀ n : Fin 40, 6 * n.val ≤ n.val.choose 2 + 21 ∧
      (6 * n.val = n.val.choose 2 + 21 → n.val = 6 ∨ n.val = 7) := by decide
  exact h ⟨d, by omega⟩

private theorem size_partition {ι : Type*} (s : Finset ι) (size : ι → ℕ)
    (hs : ∀ i ∈ s, size i = 6 ∨ size i = 7) :
    (∑ i ∈ s, size i) = 6 * s.card + (s.filter fun i => size i = 7).card := by
  calc
    (∑ i ∈ s, size i) = ∑ i ∈ s, (6 + if size i = 7 then 1 else 0) := by
      apply sum_congr rfl
      intro i hi
      rcases hs i hi with h | h <;> simp [h]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp [Nat.mul_comm]

private theorem no_packing (block : Fin 41 → Finset (Fin 39))
    (large : 267 ≤ ∑ i, (block i).card)
    (uniquePair : ∀ ⦃i j v w⦄, i ≠ j → v ≠ w →
      v ∈ block i → w ∈ block i → v ∈ block j → w ∈ block j → False) : False := by
  let pairs (i : Fin 41) := (block i).powersetCard 2
  let allPairs := (univ : Finset (Fin 39)).powersetCard 2
  have hdisjoint : (↑(univ : Finset (Fin 41)) : Set (Fin 41)).PairwiseDisjoint pairs := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun p hi hj => ?_
    have ⟨hpi, hp⟩ := mem_powersetCard.mp hi
    have hpj := (mem_powersetCard.mp hj).1
    obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.mp hp
    exact uniquePair hij hvw (hpi (by simp)) (hpi (by simp))
      (hpj (by simp)) (hpj (by simp))
  have hsubset : (univ.biUnion pairs) ⊆ allPairs := by
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ p, (mem_powersetCard.mp hi).2⟩
  have hallCard : allPairs.card = 741 := by
    simpa [allPairs] using (show Nat.choose 39 2 = 741 by decide)
  have hpairCard : (univ.biUnion pairs).card = ∑ i, (block i).card.choose 2 := by
    rw [card_biUnion hdisjoint]
    simp [pairs, card_powersetCard]
  have hupper : (∑ i, (block i).card.choose 2) ≤ 741 := by
    rw [← hpairCard, ← hallCard]
    exact card_le_card hsubset
  have hterm (i : Fin 41) := pair_bound (d := (block i).card)
    ((card_le_card (subset_univ (block i))).trans_eq (by simp))
  have hlo : (∑ i, 6 * (block i).card) ≤ ∑ i, ((block i).card.choose 2 + 21) :=
    sum_le_sum fun i _ => (hterm i).1
  have hleft : (∑ i, 6 * (block i).card) = 6 * ∑ i, (block i).card := by rw [mul_sum]
  have hright : (∑ i, ((block i).card.choose 2 + 21)) =
      (∑ i, (block i).card.choose 2) + 861 := by simp [sum_add_distrib]
  have hmass : (∑ i, (block i).card) = 267 := by omega
  have hfull : (∑ i, (block i).card.choose 2) = 741 := by omega
  have htight := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => (hterm i).1)).mp (by omega)
  have hsizes (i : Fin 41) : (block i).card = 6 ∨ (block i).card = 7 := by
    exact (hterm i).2 (htight i (mem_univ i))
  have hcover : univ.biUnion pairs = allPairs :=
    eq_of_subset_of_card_le hsubset (by rw [hallCard, hpairCard, hfull])
  let seven := (univ : Finset (Fin 41)).filter fun i => (block i).card = 7
  have hseven : seven.card = 21 := by
    have h := size_partition univ (fun i => (block i).card) fun i _ => hsizes i
    change (∑ i, (block i).card) = 6 * (univ : Finset (Fin 41)).card + seven.card at h
    simp only [card_univ, Fintype.card_fin] at h
    omega
  have hdegree (v : Fin 39) : (seven.filter fun i => v ∈ block i).card = 3 := by
    let through := (univ : Finset (Fin 41)).filter fun i => v ∈ block i
    let neighbors (i : Fin 41) := (block i).erase v
    have hmem {i : Fin 41} (hi : i ∈ through) : v ∈ block i := (mem_filter.mp hi).2
    have hd : (↑through : Set (Fin 41)).PairwiseDisjoint neighbors := by
      intro i hi j hj hij
      refine disjoint_left.mpr fun w hwi hwj => ?_
      have ⟨hwv, hwi'⟩ := mem_erase.mp hwi
      exact uniquePair hij hwv.symm (hmem hi) hwi' (hmem hj) (mem_erase.mp hwj).2
    have hunion : through.biUnion neighbors = (univ : Finset (Fin 39)).erase v := by
      ext w
      constructor
      · intro hw
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hw
        exact mem_erase.mpr ⟨(mem_erase.mp hi).1, mem_univ w⟩
      · intro hw
        have hwv := (mem_erase.mp hw).1
        have hp : ({v, w} : Finset (Fin 39)) ∈ allPairs :=
          mem_powersetCard.mpr ⟨subset_univ _, card_pair hwv.symm⟩
        rw [← hcover] at hp
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
        have hin := (mem_powersetCard.mp hi).1
        exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hin (by simp)⟩,
          mem_erase.mpr ⟨hwv, hin (by simp)⟩⟩
    have hsum : (∑ i ∈ through, (neighbors i).card) = 38 := by
      rw [← card_biUnion hd, hunion]
      simp
    have hsumSucc : (∑ i ∈ through, (block i).card) = 38 + through.card := by
      calc
        (∑ i ∈ through, (block i).card) = ∑ i ∈ through, ((neighbors i).card + 1) := by
          apply sum_congr rfl
          intro i hi
          rw [show (neighbors i).card + 1 = (block i).card from card_erase_add_one (hmem hi)]
        _ = _ := by simp [sum_add_distrib, hsum]
    have hsplit := size_partition through (fun i => (block i).card) fun i _ => hsizes i
    have hswap : through.filter (fun i => (block i).card = 7) =
        seven.filter (fun i => v ∈ block i) := by
      ext i
      simp [through, seven, and_comm]
    rw [hswap] at hsplit
    have hle : (seven.filter fun i => v ∈ block i).card ≤ through.card := by
      rw [← hswap]
      exact card_filter_le _ _
    -- Each block through v contributes five neighbors and one more if it has size seven.
    omega
  -- Count the incidences of columns with size-seven blocks in both orders.
  have hincidence :
      (∑ i ∈ seven, (block i).card) = ∑ v, (seven.filter fun i => v ∈ block i).card := by
    simp only [card_eq_sum_ones]
    calc
      (∑ i ∈ seven, ∑ v ∈ block i, 1) =
          ∑ i ∈ seven, ∑ v : Fin 39, (if v ∈ block i then 1 else 0) := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      _ = _ := by rw [sum_comm]; simp only [sum_filter]
  have hbyLayer : (∑ i ∈ seven, (block i).card) = 147 := by
    rw [sum_const_nat (m := 7) (fun i hi => (mem_filter.mp hi).2), hseven]
  have hbyColumn : (∑ v, (seven.filter fun i => v ∈ block i).card) = 117 := by
    simp [hdegree]
  omega

/-- Every binary coloring of the grid has a monochromatic box with two coordinates per axis. -/
public theorem result : ¬ claim := by
  classical
  rintro ⟨color, hfree⟩
  let label (p : Fin 41 × Fin 39) : Fin 3 × Bool :=
    Classical.choose (exists_label (fun r => color (r, p.2, p.1)))
  have hlabel (i : Fin 41) (v : Fin 39) :=
    Classical.choose_spec (exists_label (fun r => color (r, v, i)))
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card label (n := 266) (by simp)
  let block (i : Fin 41) : Finset (Fin 39) := univ.filter fun v => label (i, v) = a
  have hcount : (univ.filter fun p => label p = a).card = ∑ i, (block i).card := by
    simp only [card_eq_sum_ones, sum_filter, block]
    rw [← univ_product_univ, sum_product]
  have large : 267 ≤ ∑ i, (block i).card := by omega
  apply no_packing block large
  intro i j v w hij hvw hvi hwi hvj hwj
  have hcell (k : Fin 41) (x : Fin 39) (hx : x ∈ block k) :
      color (a.1, x, k) = a.2 ∧ color (a.1 + 1, x, k) = a.2 := by
    have heq := (mem_filter.mp hx).2
    have h := hlabel k x
    change color ((label (k, x)).1, x, k) = (label (k, x)).2 ∧
      color ((label (k, x)).1 + 1, x, k) = (label (k, x)).2 at h
    rwa [heq] at h
  have hrow : ∀ r : Fin 3, r ≠ r + 1 := by decide
  obtain ⟨h1, h2⟩ := hcell i v hvi
  obtain ⟨h3, h4⟩ := hcell i w hwi
  obtain ⟨h5, h6⟩ := hcell j v hvj
  obtain ⟨h7, h8⟩ := hcell j w hwj
  exact hfree ⟨a.1, a.1 + 1, v, w, i, j, a.2, hrow _, hvw, hij,
    h1, h2, h3, h4, h5, h6, h7, h8⟩

end D5.S3.Combinatorics.Hypergraphs.GenkinWidthThirtyNine
