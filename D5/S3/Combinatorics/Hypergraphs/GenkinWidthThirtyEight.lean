/- GID: D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.claim; result=D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.result; claim=D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.claim
   digest: A binary coloring of the 3 by 38 by 41 grid contains a monochromatic box. -/

module

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-! The width-38 case of Genkin, *Box-free colorings of three-dimensional grids*, v3,
Question 8.3 (DOI 10.5281/zenodo.24928303). -/

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.Hypergraphs.GenkinWidthThirtyEight

/-- A box-free binary coloring exists at the layer bound for width 38. -/
@[expose] public def claim : Prop :=
  ∃ color : Fin 3 × Fin 38 × Fin 41 → Bool,
    ¬ ∃ (r s : Fin 3) (v w : Fin 38) (i j : Fin 41) (b : Bool),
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

-- Evaluate Genkin's layer bound using the quotient and remainder of 38 by 6.
example :
    let q := 38 / 6
    let r := 38 % 6
    let perLayer := (6 - r) * q.choose 2 + r * (q + 1).choose 2
    perLayer = 102 ∧ 6 * (38 : ℕ).choose 2 / perLayer = 41 := by decide

private theorem pairs_le {ι α : Type*} (s : Finset ι) (t : Finset α)
    (block : ι → Finset α) (contained : ∀ i ∈ s, block i ⊆ t)
    (uniquePair : ∀ ⦃i j v w⦄, i ≠ j → v ≠ w →
      v ∈ block i → w ∈ block i → v ∈ block j → w ∈ block j → False) :
    (∑ i ∈ s, (block i).card.choose 2) ≤ t.card.choose 2 := by
  classical
  let pairs (i : ι) := (block i).powersetCard 2
  have hd : (↑s : Set ι).PairwiseDisjoint pairs := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun p hi hj => ?_
    obtain ⟨hpi, hp⟩ := mem_powersetCard.mp hi
    have hpj := (mem_powersetCard.mp hj).1
    obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.mp hp
    exact uniquePair hij hvw (hpi (by simp)) (hpi (by simp))
      (hpj (by simp)) (hpj (by simp))
  have hs : s.biUnion pairs ⊆ t.powersetCard 2 := by
    intro p hp
    obtain ⟨i, hi, hip⟩ := mem_biUnion.mp hp
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hip
    exact mem_powersetCard.mpr ⟨hsub.trans (contained i hi), hcard⟩
  have h := card_le_card hs
  rwa [card_biUnion hd, card_powersetCard, show
    (∑ i ∈ s, (pairs i).card) = ∑ i ∈ s, (block i).card.choose 2 by
      simp [pairs, card_powersetCard]] at h

private theorem sum_incidence {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : Finset α) (block : ι → Finset α) (weight : ι → ℕ) :
    (∑ i ∈ s, (block i ∩ t).card * weight i) =
      ∑ v ∈ t, ∑ i ∈ s.filter fun j => v ∈ block j, weight i := by
  simp only [card_eq_sum_ones, sum_mul, one_mul]
  calc
    (∑ i ∈ s, ∑ v ∈ block i ∩ t, weight i) =
        ∑ i ∈ s, ∑ v ∈ t, if v ∈ block i then weight i else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    _ = _ := by rw [sum_comm]; simp only [sum_filter]

private theorem block_arithmetic (d : ℕ) (hd : d ≤ 38) :
    6 * d ≤ d.choose 2 + 21 ∧
    6 - d ≤ d.choose 2 + 21 - 6 * d ∧
    2 * (6 - d) ≤ d.choose 2 + 21 - 6 * d + 1 ∧
    (d - 1) * d = 2 * d.choose 2 ∧
    (d.choose 2 + 21 - 6 * d ≤ 4 → 4 ≤ d) := by
  have h : ∀ n : Fin 39,
      6 * n.val ≤ n.val.choose 2 + 21 ∧
      6 - n.val ≤ n.val.choose 2 + 21 - 6 * n.val ∧
      2 * (6 - n.val) ≤ n.val.choose 2 + 21 - 6 * n.val + 1 ∧
      (n.val - 1) * n.val = 2 * n.val.choose 2 ∧
      (n.val.choose 2 + 21 - 6 * n.val ≤ 4 → 4 ≤ n.val) := by decide
  exact h ⟨d, by omega⟩

private theorem no_packing (block : Fin 41 → Finset (Fin 38))
    (large : 260 ≤ ∑ i, (block i).card)
    (uniquePair : ∀ ⦃i j v w⦄, i ≠ j → v ≠ w →
      v ∈ block i → w ∈ block i → v ∈ block j → w ∈ block j → False) : False := by
  classical
  let size (i : Fin 41) := (block i).card
  let cost (i : Fin 41) := (size i).choose 2 + 21 - 6 * size i
  let loss (i : Fin 41) := 6 - size i
  let through (v : Fin 38) : Finset (Fin 41) := univ.filter fun i => v ∈ block i
  let rep (v : Fin 38) := (through v).card
  let neighbors (v : Fin 38) := ∑ i ∈ through v, (size i - 1)
  let missing (v : Fin 38) := 37 - neighbors v
  have hmem (v : Fin 38) (i : Fin 41) : i ∈ through v ↔ v ∈ block i := by simp [through]
  have harith (i : Fin 41) := block_arithmetic (size i)
    ((card_le_card (subset_univ (block i))).trans_eq (by simp))
  have hpairs : (∑ i, (size i).choose 2) ≤ 703 := by
    simpa [size, show (38 : ℕ).choose 2 = 703 by decide] using
      pairs_le univ univ block (fun i _ => subset_univ (block i)) uniquePair
  have hidentity : (∑ i, (6 * size i + cost i)) = ∑ i, ((size i).choose 2 + 21) := by
    apply sum_congr rfl
    intro i _
    have h := (harith i).1
    dsimp [cost]
    omega
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hidentity
  change 260 ≤ ∑ i, size i at large
  have hmass : (∑ i, size i) = 260 := by omega
  have hcost : (∑ i, cost i) ≤ 4 := by omega
  have hsizeLower (i : Fin 41) : 4 ≤ size i :=
    (harith i).2.2.2.2 ((single_le_sum (fun j _ => Nat.zero_le (cost j)) (mem_univ i)).trans hcost)
  -- The blocks through a column give disjoint sets of other columns.
  have hneighbors (v : Fin 38) : neighbors v ≤ 37 := by
    let others (i : Fin 41) := (block i).erase v
    have hd : (↑(through v) : Set (Fin 41)).PairwiseDisjoint others := by
      intro i hi j hj hij
      refine disjoint_left.mpr fun w hwi hwj => ?_
      obtain ⟨hwv, hw⟩ := mem_erase.mp hwi
      exact uniquePair hij hwv.symm ((hmem v i).mp hi) hw
        ((hmem v j).mp hj) (mem_erase.mp hwj).2
    have hs : (through v).biUnion others ⊆ (univ : Finset (Fin 38)).erase v := by
      intro w hw
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hi).1, mem_univ w⟩
    have h := card_le_card hs
    rw [card_biUnion hd] at h
    have hcard : (∑ i ∈ through v, (others i).card) = neighbors v := by
      apply sum_congr rfl
      intro i hi
      exact card_erase_of_mem ((hmem v i).mp hi)
    simpa [hcard] using h
  have hlocal (v : Fin 38) : 5 * rep v ≤ 37 + ∑ i ∈ through v, loss i := by
    have h : (∑ i ∈ through v, 5) ≤ ∑ i ∈ through v, (size i - 1 + loss i) := by
      apply sum_le_sum
      intro i _
      have hi := hsizeLower i
      dsimp [loss]
      omega
    simp only [sum_const, nsmul_eq_mul, sum_add_distrib] at h
    have hn := hneighbors v
    change rep v * 5 ≤ neighbors v + _ at h
    omega
  have hloss_le_cost (v : Fin 38) :
      (∑ i ∈ through v, loss i) ≤ ∑ i, cost i :=
    (sum_le_sum fun i _ => (harith i).2.1).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => Nat.zero_le (cost i))
  have hrep (v : Fin 38) : rep v ≤ 8 := by
    have h := hlocal v
    have hl := hloss_le_cost v
    omega
  -- Two columns with replication eight would spend at least six units of loss.
  -- Their only possible double charge is one common block, costing at most one extra unit.
  have hhighUnique (v w : Fin 38) (hv : rep v = 8) (hw : rep w = 8) : v = w := by
    by_contra hvw
    have hcommon : ((through v) ∩ (through w)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hij
      obtain ⟨hvi, hwi⟩ := mem_inter.mp hi
      obtain ⟨hvj, hwj⟩ := mem_inter.mp hj
      exact uniquePair hij hvw ((hmem v i).mp hvi) ((hmem w i).mp hwi)
        ((hmem v j).mp hvj) ((hmem w j).mp hwj)
    have hcharge :
        (∑ i ∈ through v, loss i) + (∑ i ∈ through w, loss i) ≤
          (∑ i, cost i) + ((through v) ∩ (through w)).card := by
      have hsum (s : Finset (Fin 41)) (f : Fin 41 → ℕ) :
          (∑ i ∈ s, f i) = ∑ i, (if i ∈ s then f i else 0) := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [card_eq_sum_ones, hsum (through v), hsum (through w),
        hsum (through v ∩ through w), ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have ha := (harith i).2.1
      have hb := (harith i).2.2.1
      change loss i ≤ cost i at ha
      change 2 * loss i ≤ cost i + 1 at hb
      by_cases hi : i ∈ through v <;> by_cases hj : i ∈ through w <;>
        simp [hi, hj] <;> omega
    have hvl := hlocal v
    have hwl := hlocal w
    omega
  -- Against a baseline of seven per column, the deficit exceeds the surplus by six.
  have hrepSum : (∑ v, rep v) = 260 := by
    have h := sum_incidence univ univ block (fun _ => 1)
    simpa [inter_univ, through, rep, size, hmass] using h.symm
  have hdeficit :
      (∑ v : Fin 38, (7 - rep v)) = 6 + ∑ v : Fin 38, (rep v - 7) := by
    have h : (∑ v : Fin 38, (rep v + (7 - rep v))) =
        ∑ v : Fin 38, (7 + (rep v - 7)) := by
      apply sum_congr rfl
      intro v _
      omega
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    omega
  have hsurplus : (∑ v : Fin 38, (rep v - 7)) ≤ 1 := by
    have h : (∑ v : Fin 38, (rep v - 7)) = (univ.filter fun v => rep v = 8).card := by
      rw [card_eq_sum_ones, sum_filter]
      apply sum_congr rfl
      intro v _
      have hr := hrep v
      split <;> omega
    rw [h]
    exact card_le_one.mpr fun v hv w hw => hhighUnique v w
      (mem_filter.mp hv).2 (mem_filter.mp hw).2
  -- From the block side, each other block is met in at most one column.
  have hintersection (i : Fin 41) : (∑ v ∈ block i, (rep v - 1)) ≤ 40 := by
    let otherBlocks (v : Fin 38) := (through v).erase i
    have hd : (↑(block i) : Set (Fin 38)).PairwiseDisjoint otherBlocks := by
      intro v hv w hw hvw
      refine disjoint_left.mpr fun j hjv hjw => ?_
      obtain ⟨hji, hj⟩ := mem_erase.mp hjv
      exact uniquePair hji.symm hvw hv hw ((hmem v j).mp hj)
        ((hmem w j).mp (mem_erase.mp hjw).2)
    have hs : (block i).biUnion otherBlocks ⊆ (univ : Finset (Fin 41)).erase i := by
      intro j hj
      obtain ⟨v, _, hv⟩ := mem_biUnion.mp hj
      exact mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ j⟩
    have h := card_le_card hs
    rw [card_biUnion hd] at h
    have hcard : (∑ v ∈ block i, (otherBlocks v).card) = ∑ v ∈ block i, (rep v - 1) := by
      apply sum_congr rfl
      intro v hv
      exact card_erase_of_mem ((hmem v i).mpr hv)
    simpa [hcard] using h
  have hsize (i : Fin 41) : size i ≤ 7 := by
    have h : (∑ v ∈ block i, 6) ≤ ∑ v ∈ block i, ((rep v - 1) + (7 - rep v)) := by
      apply sum_le_sum
      intro v _
      omega
    simp only [sum_const, nsmul_eq_mul, sum_add_distrib] at h
    change size i * 6 ≤ _ at h
    have hi := hintersection i
    have hd : (∑ v ∈ block i, (7 - rep v)) ≤ ∑ v : Fin 38, (7 - rep v) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    omega
  -- Each uncovered pair contributes one missing neighbor at each endpoint.
  have hmissingSum : (∑ v, missing v) + 2 * (∑ i, cost i) = 8 := by
    have htotal : (∑ v, neighbors v) = 2 * ∑ i, (size i).choose 2 := by
      rw [mul_sum]
      calc
        (∑ v, neighbors v) = ∑ i, ((size i - 1) * size i) := by
          simpa [neighbors, size, through, mul_comm] using
            (sum_incidence univ univ block (fun i => size i - 1)).symm
        _ = _ := sum_congr rfl fun i _ => (harith i).2.2.2.1
    have h : (∑ v, (missing v + neighbors v)) = ∑ _ : Fin 38, 37 := by
      apply sum_congr rfl
      intro v _
      have hv := hneighbors v
      dsimp [missing]
      omega
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    omega
  have hmissing (v : Fin 38) : 37 ≤ missing v + 6 * rep v := by
    have h : neighbors v ≤ ∑ i ∈ through v, 6 :=
      sum_le_sum fun i _ => by have hi := hsize i; omega
    simp only [sum_const, nsmul_eq_mul] at h
    change neighbors v ≤ rep v * 6 at h
    dsimp [missing]
    omega
  have hdefLe (v : Fin 38) : 7 - rep v ≤ missing v := by
    have h := hmissing v
    omega
  have hcostOne : (∑ i, cost i) ≤ 1 := by
    have h : (∑ v : Fin 38, (7 - rep v)) ≤ ∑ v, missing v :=
      sum_le_sum fun v _ => hdefLe v
    omega
  have hrepLower (v : Fin 38) : 6 ≤ rep v := by
    by_contra! hv
    have h : (∑ w : Fin 38, ((7 - rep w) + (if w = v then 5 else 0))) ≤
        ∑ w, missing w := by
      apply sum_le_sum
      intro w _
      by_cases hw : w = v
      · subst w
        have hl := hmissing v
        simp only [eq_self, ite_true]
        omega
      · simpa [hw] using hdefLe w
    rw [sum_add_distrib] at h
    simp at h
    omega
  have hrepUpper (v : Fin 38) : rep v ≤ 7 := by
    have h := hlocal v
    have hl := hloss_le_cost v
    omega
  let low : Finset (Fin 38) := univ.filter fun v => rep v = 6
  have hlow : low.card = 6 := by
    have hzero : (∑ v : Fin 38, (rep v - 7)) = 0 :=
      sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (hrepUpper v)
    have h : (∑ v : Fin 38, (7 - rep v)) = low.card := by
      rw [card_eq_sum_ones, sum_filter]
      apply sum_congr rfl
      intro v _
      have hl := hrepLower v
      have hu := hrepUpper v
      split <;> omega
    omega
  let seven : Finset (Fin 41) := univ.filter fun i => size i = 7
  have hlowInSeven (i : Fin 41) (hi : i ∈ seven) : 2 ≤ (block i ∩ low).card := by
    have h : (∑ v ∈ block i, (rep v - 1 + if v ∈ low then 1 else 0)) =
        ∑ _ ∈ block i, 6 := by
      apply sum_congr rfl
      intro v _
      have hl := hrepLower v
      have hu := hrepUpper v
      simp only [low, mem_filter, mem_univ, true_and]
      split <;> omega
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, ← card_eq_sum_ones] at h
    simp only [sum_const, nsmul_eq_mul] at h
    have hs : size i = 7 := (mem_filter.mp hi).2
    have hh := hintersection i
    change _ + _ = size i * 6 at h
    omega
  -- At most fifteen low-column pairs are available across the size-seven blocks.
  have hlowPairs : (∑ i ∈ seven, (block i ∩ low).card.choose 2) ≤ 15 := by
    have h := pairs_le seven low (fun i => block i ∩ low) (fun _ _ => inter_subset_right)
      (by
        intro i j v w hij hvw hv hw hv' hw'
        exact uniquePair hij hvw
          (mem_inter.mp hv).1 (mem_inter.mp hw).1 (mem_inter.mp hv').1 (mem_inter.mp hw').1)
    simpa [hlow, show (6 : ℕ).choose 2 = 15 by decide] using h
  have hsmall (i : Fin 41) : (block i ∩ low).card ≤ 6 :=
    (card_le_card inter_subset_right).trans_eq hlow
  have hpairLower : seven.card ≤ ∑ i ∈ seven, (block i ∩ low).card.choose 2 := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro i hi
    have h : ∀ k : Fin 7, 2 ≤ k.val → 1 ≤ k.val.choose 2 := by decide
    let k : Fin 7 := ⟨(block i ∩ low).card, by have hs := hsmall i; omega⟩
    exact h k (by simpa [k] using hlowInSeven i hi)
  have hincUpper : (∑ i ∈ seven, (block i ∩ low).card) ≤ 30 := by
    have h : (∑ i ∈ seven, (block i ∩ low).card) ≤
        ∑ i ∈ seven, (1 + (block i ∩ low).card.choose 2) := by
      apply sum_le_sum
      intro i _
      have hnum : ∀ k : Fin 7, k.val ≤ 1 + k.val.choose 2 := by decide
      let k : Fin 7 := ⟨(block i ∩ low).card, by have hs := hsmall i; omega⟩
      exact hnum k
    rw [sum_add_distrib, ← card_eq_sum_ones] at h
    have hp : seven.card ≤ 15 := le_trans hpairLower hlowPairs
    omega
  -- Each replication-six column needs at least seven size-seven blocks minus its missing pairs.
  let sevenThrough (v : Fin 38) := (seven.filter fun i => v ∈ block i).card
  have hincLower : 34 ≤ ∑ v ∈ low, sevenThrough v := by
    have hlocalSeven (v : Fin 38) (hv : v ∈ low) : 7 ≤ missing v + sevenThrough v := by
      have hr : rep v = 6 := (mem_filter.mp hv).2
      have h : neighbors v ≤ ∑ i ∈ through v, (5 + if i ∈ seven then 1 else 0) := by
        apply sum_le_sum
        intro i _
        have hi := hsize i
        simp only [seven, mem_filter, mem_univ, true_and]
        split <;> omega
      have hswap : (through v).filter (fun i => i ∈ seven) =
          seven.filter (fun i => v ∈ block i) := by
        ext i
        simp [hmem, and_comm]
      rw [sum_add_distrib, ← sum_filter, hswap, ← card_eq_sum_ones] at h
      simp only [sum_const, nsmul_eq_mul] at h
      change neighbors v ≤ rep v * 5 + sevenThrough v at h
      dsimp [missing]
      omega
    have h : (∑ _ ∈ low, 7) ≤ ∑ v ∈ low, (missing v + sevenThrough v) :=
      sum_le_sum hlocalSeven
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hlow] at h
    have hm : (∑ v ∈ low, missing v) ≤ ∑ v, missing v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    omega
  have hinc : (∑ i ∈ seven, (block i ∩ low).card) = ∑ v ∈ low, sevenThrough v := by
    simpa [sevenThrough] using sum_incidence seven low block (fun _ => 1)
  omega

/-- Every binary coloring of the grid has a monochromatic box with two coordinates per axis. -/
public theorem result : ¬ claim := by
  classical
  rintro ⟨color, hfree⟩
  let label (p : Fin 41 × Fin 38) : Fin 3 × Bool :=
    Classical.choose (exists_label (fun r => color (r, p.2, p.1)))
  have hlabel (i : Fin 41) (v : Fin 38) :=
    Classical.choose_spec (exists_label (fun r => color (r, v, i)))
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card label (n := 259) (by simp)
  let block (i : Fin 41) : Finset (Fin 38) := univ.filter fun v => label (i, v) = a
  have hcount : (univ.filter fun p => label p = a).card = ∑ i, (block i).card := by
    simp only [card_eq_sum_ones, sum_filter, block]
    rw [← univ_product_univ, sum_product]
  have large : 260 ≤ ∑ i, (block i).card := by omega
  apply no_packing block large
  intro i j v w hij hvw hvi hwi hvj hwj
  have hcell (k : Fin 41) (x : Fin 38) (hx : x ∈ block k) :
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

end D5.S3.Combinatorics.Hypergraphs.GenkinWidthThirtyEight
