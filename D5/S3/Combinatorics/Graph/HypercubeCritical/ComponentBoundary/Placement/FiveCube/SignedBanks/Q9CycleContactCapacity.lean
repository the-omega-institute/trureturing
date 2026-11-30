/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9CycleContactCapacity
   generality: I
   mirror-B: none(waiver:lean-only-research-delivery)
   mirror-E: none(waiver:lean-only-research-delivery)
   anchors: []
   utility: none
   digest: Forbidden cross contacts bound the chosen occupancy of a complementary cycle. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleShellCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeBitMoves

/-! Graph separation and forbidden contacts imply the complementary-cycle capacity bound. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9CycleContactCapacity

open Finset
open BalancedCriticalSpectrum (Q)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open Q9ChosenBankTransport (lift transverse)
open Q9CycleShellCapacity
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open private differingAxes mem_minimumDisplacements from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity

/-- Decode a transverse bank and a free word in the normalized coordinate order. -/
def vertex : Fin 16 × Fin 32 ≃ Q 9 :=
  ((Equiv.prodComm _ _).trans
    (((BitVec.equivFin (m := 5)).symm.toEquiv.trans (cubeBitVec 5)).prodCongr
      ((BitVec.equivFin (m := 4)).symm.toEquiv.trans (cubeBitVec 4)))).trans
    (Fin.appendEquiv 5 4)

theorem vertex_apply (p : Fin 16) (u : Fin 32) :
    vertex (p, u) = lift (cubeBitVec 5 (BitVec.ofFin u)) (cubeBitVec 4 (BitVec.ofFin p)) :=
  rfl

private def word (p : Fin 16) (u : Fin 32) : BitVec 9 :=
  BitVec.ofFin (w := 4) p ++ BitVec.ofFin (w := 5) u

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Check the two equivalent decodings on all 512 vertices.
private theorem vertex_word :
    ∀ (p : Fin 16) (u : Fin 32), vertex (p, u) = cubeBitVec 9 (word p u) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Compare the graph parity and encoded parity on all 512 vertices.
private theorem vertex_parity :
    ∀ (p : Fin 16) (u : Fin 32), parity (vertex (p, u)) = false ↔
      chosenParity p.val u.val = true := by
  decide +kernel

private def shift {n : ℕ} (x s : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨x.val ^^^ s.val, Nat.xor_lt_two_pow x.isLt s.isLt⟩

private abbrev bankShift := shift (n := 4)
private abbrev freeShift := shift (n := 5)

private def bitAxes (d : BitVec 9) : Finset (Fin 9) :=
  univ.filter fun i => cubeBitVec 9 d i = true

private theorem differingAxes_xor (v d : BitVec 9) :
    differingAxes (cubeBitVec 9 v) (cubeBitVec 9 (v ^^^ d)) = bitAxes d := by
  ext i
  simp only [differingAxes, bitAxes, mem_filter, mem_univ, true_and]
  change v.getLsbD i.val ≠ (v ^^^ d).getLsbD i.val ↔ d.getLsbD i.val = true
  rw [BitVec.getLsbD_xor]
  cases v.getLsbD i.val <;> cases d.getLsbD i.val <;> decide

private theorem axes_shift (p s : Fin 16) (u t : Fin 32) :
    differingAxes (vertex (bankShift p s, freeShift u t)) (vertex (p, u)) = bitAxes (word s t) := by
  have hword : word (bankShift p s) (freeShift u t) = word p u ^^^ word s t := by
    exact (BitVec.xor_append
      (x₁ := BitVec.ofFin (w := 4) p) (x₂ := BitVec.ofFin (w := 4) s)
      (y₁ := BitVec.ofFin (w := 5) u) (y₂ := BitVec.ofFin (w := 5) t)).symm
  rw [vertex_word, vertex_word, hword]
  simpa [BitVec.xor_assoc] using differingAxes_xor (word p u ^^^ word s t) (word s t)

private theorem dist_shift (p s : Fin 16) (u t : Fin 32) :
    hammingDist (vertex (bankShift p s, freeShift u t)) (vertex (p, u)) =
      (bitAxes (word s t)).card :=
  congrArg Finset.card (axes_shift p s u t)

private theorem shift_bank_zero (p : Fin 16) : bankShift p 0 = p := by
  apply Fin.ext
  exact Nat.xor_zero p.val

private theorem shift_free_zero (u : Fin 32) : freeShift u 0 = u := by
  apply Fin.ext
  exact Nat.xor_zero u.val

private theorem transverse_contact :
    ∀ s : Fin 16, s.val ∈ transverseSteps →
      (bitAxes (word s 0)).card = 1 ∧ (bitAxes (word s 1)).card = 2 ∧
      ∃ i : Fin 4, bitAxes (word s 1) = {0, transverse i} := by
  decide +kernel

private theorem transverse_parity :
    ∀ (p s : Fin 16), s.val ∈ transverseSteps →
      oddBits 4 (bankShift p s).val = !(oddBits 4 p.val) := by
  decide +kernel

private theorem free_contact :
    ∀ t : Fin 32, t.val ∈ freeSteps → (bitAxes (word 0 t)).card = 1 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
-- Check the parity change for all free shifts.
private theorem free_parity :
    ∀ (u t : Fin 32), t.val ∈ freeSteps →
      oddBits 5 (freeShift u t).val = !(oddBits 5 u.val) := by
  decide +kernel

private theorem free_pair_contact :
    ∀ t : Fin 32, t.val ∈ freePairSteps →
      (bitAxes (word 0 t)).card = 2 ∧ bitAxes (word 0 t) ⊆ univ.map free := by
  decide +kernel

set_option maxHeartbeats 2000000 in
-- Check parity preservation for all free pair shifts.
private theorem free_pair_parity :
    ∀ (u t : Fin 32), t.val ∈ freePairSteps →
      oddBits 5 (freeShift u t).val = oddBits 5 u.val := by
  decide +kernel

private theorem transverse_neighbour (p : Fin 16) :
    ∃ s : Fin 16, s.val ∈ transverseSteps ∧ inCycle (bankShift p s).val = true := by
  have h : 0 < transverseSteps.countP (fun s => inCycle (p.val ^^^ s)) := by
    rw [cycle_neighbour_count p]
    decide
  obtain ⟨s, hs, hc⟩ := List.countP_pos_iff.mp h
  have hlt : s < 16 := by simp [transverseSteps] at hs; omega
  exact ⟨⟨s, hlt⟩, hs, hc⟩

private theorem wordMask_bit (test : ℕ → Bool) (u : Fin 32) :
    (wordMask test).testBit u.val = test u.val := by
  have h (words : List ℕ) (mask : ℕ) :
      (words.foldl (fun m v => if test v then m ||| (1 <<< v) else m) mask).testBit u.val =
        (mask.testBit u.val || (test u.val && decide (u.val ∈ words))) := by
    induction words generalizing mask with
    | nil => simp
    | cons v words ih =>
      rw [List.foldl_cons, ih]
      by_cases hv : v = u.val
      · subst v
        cases ht : test u.val <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
      · cases ht : test v <;>
          simp [hv, Ne.symm hv, Nat.shiftLeft_eq]
  simpa [wordMask, freeWords, List.mem_range, u.isLt] using h (List.range 32) 0

private theorem count_range (n : ℕ) (test : ℕ → Bool) :
    (List.range n).countP test = ∑ i : Fin n, if test i.val then 1 else 0 := by
  have hrange : (List.range n).toFinset = Finset.range n := by
    ext i
    simp
  rw [Fin.sum_univ_eq_sum_range (fun i => if test i = true then 1 else 0),
    ← Finset.card_filter, ← hrange]
  exact (List.nodup_range.card_eq_countP (P := fun i => test i = true)).symm

private theorem sum_range_fold (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun a i => a + f i) 0 = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

private theorem chosen_count (code : ℕ) :
    (univ.filter fun x : Fin 16 × Fin 32 => chosenAt code x.1.val x.2.val = true).card =
      4 * freeOccupancy code := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  unfold freeOccupancy freeWords
  rw [count_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  cases hu : (chosenFreeMask code).testBit u.val
  · simp [chosenAt, hu]
  · simp only [chosenAt, hu, Bool.and_true, ite_true, mul_one]
    rw [← count_range 16 (fun p => inCycle p && chosenParity p u.val)]
    cases hpar : oddBits 5 u.val
    · simpa only [chosenParity, hpar, show oddBits 5 0 = false by decide] using
        cycle_parity_counts.1
    · simpa only [chosenParity, hpar, show oddBits 5 1 = true by decide] using
        cycle_parity_counts.2

/-- Available chosen vertices of the second color, decoded in the actual cube. -/
def availableVertices (anchor : Anchor) (label : Label) : Finset (Q 9) :=
  (univ.filter fun x : Fin 16 × Fin 32 => allowedAt anchor label.val x.1.val x.2.val = true).map
    vertex.toEmbedding

private theorem capacity_eq_counts (anchor : Anchor) (label : Label) :
    capacity anchor label.val =
      4 * freeOccupancy label.val + (availableVertices anchor label).card := by
  rw [availableVertices, Finset.card_map, Finset.card_filter, Fintype.sum_prod_type]
  let row := allowedAt anchor label.val
  change 4 * freeOccupancy label.val +
    (List.range 16).foldl (fun total bank => total + freeWords.countP (row bank)) 0 =
    4 * freeOccupancy label.val + ∑ p : Fin 16, ∑ u : Fin 32, if row p.val u.val then 1 else 0
  rw [sum_range_fold 16 (fun bank => freeWords.countP (row bank))]
  have hsum : (∑ p : Fin 16, freeWords.countP (row p.val)) =
      ∑ p : Fin 16, ∑ u : Fin 32, if row p.val u.val then 1 else 0 :=
    Finset.sum_congr rfl fun p _ => count_range 32 (row p.val)
  exact congrArg (fun k => 4 * freeOccupancy label.val + k) hsum

section Contact

variable {C D : Finset (Q 9)} {label : Label} {anchor : Anchor}
  (hchosen : ∀ (p : Fin 16) (u : Fin 32),
    (vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = false) ↔
      chosenAt label.val p.val u.val = true)
  (hopposite : ∀ (p : Fin 16) (u : Fin 32),
    oppositeAt label.val p.val u.val = true → vertex (p, u) ∈ C)
  (hmixed : ∀ (p : Fin 16) (u : Fin 32), inCycle p.val = true →
    vertex (p, u) ∈ D → parity (vertex (p, u)) = false → mixed anchor p.val = true)
  (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
  (hfree : ∀ T ∈ minimumDisplacements C D false 2, ¬ T ⊆ univ.map free)
  (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
    minimumDisplacements C D false 2)

include hchosen hopposite hmixed hsep hfree haxis in
/-- Every chosen vertex of the second color is available in the shell model. -/
theorem allowedAt_of_mem {p : Fin 16} {u : Fin 32}
    (hD : vertex (p, u) ∈ D) (hpar : parity (vertex (p, u)) = false) :
    allowedAt anchor label.val p.val u.val = true := by
  let a := chosenFreeMask label.val
  let b := oppositeFreeMask a
  have hp := (vertex_parity p u).mp hpar
  have chosen (q : Fin 16) (v : Fin 32) (hq : inCycle q.val = true)
      (hv : chosenParity q.val v.val = true) (hb : a.testBit v.val = true) :
      vertex (q, v) ∈ C ∧ parity (vertex (q, v)) = false :=
    (hchosen q v).mpr (by simp [chosenAt, hq, hv, a, hb])
  have opposite (q : Fin 16) (v : Fin 32) (hq : inCycle q.val = true)
      (hv : chosenParity q.val v.val = false) (hb : b.testBit v.val = true) :
      vertex (q, v) ∈ C :=
    hopposite q v (by simp [oppositeAt, hq, hv, b, a, hb])
  have separated (q : Fin 16) (v : Fin 32)
      (hd : hammingDist (vertex (q, v)) (vertex (p, u)) < 2) :
      vertex (q, v) ∉ C :=
    fun hc => (Nat.not_le_of_lt hd) (hsep _ hc _ hD)
  have contact (s : Fin 16) (t : Fin 32)
      (hc : vertex (bankShift p s, freeShift u t) ∈ C ∧
        parity (vertex (bankShift p s, freeShift u t)) = false)
      (hd : (bitAxes (word s t)).card = 2) :
      bitAxes (word s t) ∈ minimumDisplacements C D false 2 :=
    mem_minimumDisplacements.mpr ⟨_, hc.1, _, hD, hc.2,
      (dist_shift p s u t).trans hd, axes_shift p s u t⟩
  obtain ⟨s, hs, hq⟩ := transverse_neighbour p
  have ⟨h1, h2, i, hi⟩ := transverse_contact s hs
  have hqpar : chosenParity (bankShift p s).val u.val = false := by
    rw [chosenParity, transverse_parity p s hs]
    cases h : oddBits 4 p.val <;> simp_all [chosenParity]
  have hshiftpar : chosenParity (bankShift p s).val (freeShift u 1).val = true := by
    rw [chosenParity, transverse_parity p s hs, free_parity u 1 (by decide)]
    simpa [chosenParity] using hp
  have htransverse : (transverseBlocked a b).testBit u.val = false := by
    rw [transverseBlocked, wordMask_bit, Bool.or_eq_false_iff]
    constructor
    · apply Bool.eq_false_iff.mpr
      intro hb
      have hd := dist_shift p s u 0
      rw [shift_free_zero, h1] at hd
      exact separated (bankShift p s) u (by omega) (opposite (bankShift p s) u hq hqpar hb)
    · apply Bool.eq_false_iff.mpr
      intro ha
      have hc := chosen (bankShift p s) (freeShift u 1) hq hshiftpar ha
      exact haxis i (hi ▸ contact s 1 hc h2)
  change (chosenParity p.val u.val &&
    !(blockedInBank anchor (freeBlocked a b) (transverseBlocked a b) p.val).testBit u.val) = true
  rw [hp, Bool.true_and]
  by_cases hcycle : inCycle p.val = true
  · have hm := hmixed p u hcycle hD hpar
    simp only [blockedInBank, hcycle, hm, ite_true, Nat.testBit_or, htransverse,
      Bool.or_false, Bool.not_eq_true']
    rw [freeBlocked, wordMask_bit]
    have hs0 : a.testBit u.val = false := by
      apply Bool.eq_false_iff.mpr
      intro ha
      exact separated p u (by simp) (chosen p u hcycle hp ha).1
    have hs1 : freeDegree b u.val = 0 := by
      apply List.countP_eq_zero.mpr
      intro t ht hb
      have htlt : t < 32 := by simp [freeSteps] at ht; omega
      let d : Fin 32 := ⟨t, htlt⟩
      have hv : chosenParity p.val (freeShift u d).val = false := by
        rw [chosenParity, free_parity u d ht]
        cases h : oddBits 4 p.val <;> simp_all [chosenParity]
      have hd := dist_shift p 0 u d
      rw [shift_bank_zero, free_contact d ht] at hd
      exact separated p (freeShift u d) (by omega) (opposite p (freeShift u d) hcycle hv hb)
    have hs2 : freePairSteps.any (fun t => a.testBit (u.val ^^^ t)) = false := by
      rw [List.any_eq_false]
      intro t ht
      have htlt : t < 32 := by simp [freePairSteps] at ht; omega
      let d : Fin 32 := ⟨t, htlt⟩
      have hv : chosenParity p.val (freeShift u d).val = true := by
        rw [chosenParity, free_pair_parity u d ht]
        exact hp
      have ⟨hd, he⟩ := free_pair_contact d ht
      intro ha
      have hc := chosen p (freeShift u d) hcycle hv ha
      apply hfree _ _ he
      exact contact 0 d (by simpa only [shift_bank_zero] using hc) hd
    simp [hs0, hs1, hs2]
  · simp [blockedInBank, hcycle, htransverse]

include hchosen in
/-- The first term of the capacity formula is exactly the graph's chosen count. -/
theorem capacity_eq_chosen_card_add_available :
    capacity anchor label.val =
      (C.filter fun x => parity x = false).card + (availableVertices anchor label).card := by
  have hm :
      ((univ.filter fun x : Fin 16 × Fin 32 =>
        chosenAt label.val x.1.val x.2.val = true).map vertex.toEmbedding) =
        C.filter (fun x => parity x = false) := by
    ext x
    obtain ⟨⟨p, u⟩, rfl⟩ := vertex.surjective x
    change vertex.toEmbedding (p, u) ∈ _ ↔ _
    rw [mem_map']
    simpa only [mem_filter, mem_univ, true_and] using (hchosen p u).symm
  rw [← hm, card_map, chosen_count, capacity_eq_counts]

include hchosen hopposite hmixed hsep hfree haxis in
/-- A nonzero cubic shell bounds the two chosen color classes by 110 vertices. -/
theorem chosen_card_add_le_110 (hnonzero : label.val ≠ 0)
    (hcubic : chosenCubic label.val = true) :
    (C.filter fun x => parity x = false).card +
      (D.filter fun x => parity x = false).card ≤ 110 := by
  have hD : (D.filter fun x => parity x = false) ⊆ availableVertices anchor label := by
    intro x hx
    obtain ⟨⟨p, u⟩, rfl⟩ := vertex.surjective x
    obtain ⟨hd, hp⟩ := mem_filter.mp hx
    change vertex.toEmbedding (p, u) ∈ _
    rw [availableVertices, mem_map']
    exact mem_filter.mpr
      ⟨mem_univ _, allowedAt_of_mem hchosen hopposite hmixed hsep hfree haxis hd hp⟩
  calc
    _ ≤ (C.filter fun x => parity x = false).card + (availableVertices anchor label).card :=
      Nat.add_le_add_left (card_le_card hD) _
    _ = capacity anchor label.val := (capacity_eq_chosen_card_add_available hchosen).symm
    _ ≤ 110 := capacity_le_110 label anchor hnonzero hcubic

end Contact

#print axioms allowedAt_of_mem
#print axioms capacity_eq_chosen_card_add_available
#print axioms chosen_card_add_le_110

end Q9CycleContactCapacity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
