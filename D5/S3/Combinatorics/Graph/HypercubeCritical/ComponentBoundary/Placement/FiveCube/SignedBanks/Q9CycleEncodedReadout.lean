import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleContactCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9RankOneAnchoredShell
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9DescendingEdgeParity

/-! The repeated cycle banks convert the unsigned degree equations to two free profiles. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9CycleEncodedReadout

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced flip)
open BalancedCubeComponentBoundary (directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport lift transverse)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9TransverseSelfDual (code)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9RankOneAnchoredShell (exists_cycle_chosen_label)
open Q9CycleShellCapacity
open Q9CycleContactCapacity (vertex vertex_apply chosen_card_add_le_110)
open private flip_parity balanced_neighbour_parity indicator from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9DescendingEdgeParity
open private shift bankShift freeShift vertex_parity wordMask_bit from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleContactCapacity
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3

private def step {n : ℕ} (i : Fin n) : Fin (2 ^ n) := Fin.ofNat _ (2 ^ i.val)

private theorem flip_free : ∀ (p : Fin 16) (u : Fin 32) (i : Fin 5),
    flip (vertex (p, u)) (i.castAdd 4) = vertex (p, freeShift u (step i)) := by
  decide +kernel

private theorem flip_bank : ∀ (p : Fin 16) (u : Fin 32) (i : Fin 4),
    flip (vertex (p, u)) (transverse i) = vertex (bankShift p (step i), u) := by
  decide +kernel

private theorem free_count (mask : ℕ) (u : Fin 32) : freeDegree mask u.val =
    ∑ i : Fin 5, if mask.testBit (freeShift u (step i)).val then 1 else 0 := by
  rw [freeDegree, freeSteps]
  simp only [List.countP_cons, List.countP_nil, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [shift, step, add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem cycle_count (p : Fin 16) :
    (∑ i : Fin 4, if inCycle (bankShift p (step i)).val then 1 else 0) = 2 := by
  revert p
  decide +kernel

private theorem transverse_count (p : Fin 16) (present : Bool) :
    (∑ i : Fin 4,
      if inCycle (bankShift p (step i)).val = true ∧ present = true then 1 else 0 : ℕ) =
      if present then 2 else 0 := by
  cases present
  · simp
  · simpa only [and_true, ite_true] using cycle_count p

open Classical in
private theorem directions_count {C : Finset (Q 9)} (p : Fin 16) (u : Fin 32) :
    (directions C (vertex (p, u))).card =
      (∑ i : Fin 5, if vertex (p, freeShift u (step i)) ∈ C then 1 else 0) +
      (∑ i : Fin 4, if vertex (bankShift p (step i), u) ∈ C then 1 else 0) := by
  rw [directions, card_eq_sum_ones, sum_filter, Fin.sum_univ_add (a := 5) (b := 4)]
  simp only [flip_free, show ∀ i : Fin 4, Fin.natAdd 5 i = transverse i from fun _ => rfl,
    flip_bank]

private theorem parity_flip {x : Q 9} {i : Fin 9} : parity (flip x i) = !(parity x) :=
  flip_parity x i

open Classical in
private theorem readRow {C : Finset (Q 9)} (label : Label)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hchosen : ∀ (p : Fin 16) (u : Fin 32),
      (vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = false) ↔
        chosenAt label.val p.val u.val = true)
    (p : Fin 16) (u : Fin 32) :
    (vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = true) ↔
      oppositeAt label.val p.val u.val = true := by
  let mask := chosenFreeMask label.val
  by_cases hp : parity (vertex (p, u)) = false
  · simp [hp, oppositeAt, (vertex_parity p u).mp hp]
  have hp' : parity (vertex (p, u)) = true := Bool.eq_true_of_not_eq_false hp
  have hcpar : chosenParity p.val u.val = false := by
    by_contra hnot
    exact hp ((vertex_parity p u).mpr (Bool.eq_true_of_not_eq_false hnot))
  have hf (i : Fin 5) : vertex (p, freeShift u (step i)) ∈ C ↔
      inCycle p.val = true ∧ mask.testBit (freeShift u (step i)).val = true := by
    have hpar : parity (vertex (p, freeShift u (step i))) = false := by
      rw [← flip_free, parity_flip, hp']
      rfl
    simpa [hpar, chosenAt, (vertex_parity _ _).mp hpar, mask] using hchosen p (freeShift u (step i))
  have ht (i : Fin 4) : vertex (bankShift p (step i), u) ∈ C ↔
      inCycle (bankShift p (step i)).val = true ∧ mask.testBit u.val = true := by
    have hpar : parity (vertex (bankShift p (step i), u)) = false := by
      rw [← flip_bank, parity_flip, hp']
      rfl
    simpa [hpar, chosenAt, (vertex_parity _ _).mp hpar, mask] using hchosen (bankShift p (step i)) u
  have hrow := balanced_neighbour_parity hr hb (vertex (p, u))
  rw [directions_count, Nat.cast_add] at hrow
  simp_rw [hf, ht] at hrow
  rw [transverse_count] at hrow
  have hcast : Nat.cast (R := ZMod 2) (if mask.testBit u.val then 2 else 0) = 0 := by
    cases mask.testBit u.val <;> decide +kernel
  rw [hcast, add_zero] at hrow
  simp only [oppositeAt, hp', hcpar]
  simp only [and_true, Bool.not_false, Bool.and_true, Bool.and_eq_true_iff, oppositeFreeMask,
    wordMask_bit, beq_iff_eq, ← Nat.odd_iff]
  by_cases hc : inCycle p.val = true
  · simp only [hc, true_and] at hrow ⊢
    rw [← free_count] at hrow
    by_cases hx : vertex (p, u) ∈ C
    · simp only [hx, true_iff]
      exact ZMod.natCast_eq_one_iff_odd.mp (by simpa [indicator, hx] using hrow)
    · simp only [hx, false_iff]
      exact Nat.not_odd_iff_even.mpr
        (ZMod.natCast_eq_zero_iff_even.mp (by simpa [indicator, hx] using hrow))
  · have hx : vertex (p, u) ∉ C := by
      intro hx
      simp [hc, indicator, hx] at hrow
    simp [hc, hx]

open Classical in
/-- The opposite parity of the cycle is recovered from the chosen shell by free neighbour parity. -/
theorem oppositeAt_iff {C : Finset (Q 9)} {label : Label}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hchosen : ∀ (p : Fin 16) (u : Fin 32),
      (vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = false) ↔
        chosenAt label.val p.val u.val = true)
    (p : Fin 16) (u : Fin 32) :
    oppositeAt label.val p.val u.val = true ↔
      vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = true :=
  (readRow label hr hb hchosen p u).symm

private def matchingBank (u : Fin 32) : Fin 16 := if oddBits 5 u.val then 1 else 0

private theorem matching_bank : ∀ u : Fin 32,
    inCycle (matchingBank u).val = true ∧ chosenParity (matchingBank u).val u.val = true := by
  decide +kernel

open Classical in
/-- At a selected free word, the cubicity test is the degree in a matching cycle bank. -/
theorem chosenCubic_of_regular {C : Finset (Q 9)} {label : Label}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hchosen : ∀ (p : Fin 16) (u : Fin 32),
      (vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = false) ↔
        chosenAt label.val p.val u.val = true) :
    chosenCubic label.val = true := by
  let mask := chosenFreeMask label.val
  let readout := oppositeFreeMask mask
  change cubicOnChosen mask readout = true
  apply List.all_eq_true.mpr
  intro w hw
  let u : Fin 32 := ⟨w, List.mem_range.mp hw⟩
  change (!mask.testBit u.val ||
    (freeDegree readout u.val + (if readout.testBit u.val then 2 else 0) == 3)) = true
  cases hu : mask.testBit u.val
  · simp
  let p := matchingBank u
  obtain ⟨hp, hpar⟩ := matching_bank u
  have hvertex := (hchosen p u).mpr (by simp [chosenAt, p, hp, hpar, mask, hu])
  have hf (i : Fin 5) : vertex (p, freeShift u (step i)) ∈ C ↔
      readout.testBit (freeShift u (step i)).val = true := by
    have hpar' : parity (vertex (p, freeShift u (step i))) = true := by
      rw [← flip_free, parity_flip, hvertex.2]
      rfl
    have hword : chosenParity p.val (freeShift u (step i)).val = false := by
      cases h : chosenParity p.val (freeShift u (step i)).val
      · rfl
      · have hfalse := (vertex_parity p _).mpr h
        simp [hpar'] at hfalse
    simpa [oppositeAt, show inCycle p.val = true from hp, hword, hpar', readout, mask]
      using (oppositeAt_iff hr hb hchosen p (freeShift u (step i))).symm
  have ht (i : Fin 4) : vertex (bankShift p (step i), u) ∈ C ↔
      inCycle (bankShift p (step i)).val = true ∧ readout.testBit u.val = true := by
    have hpar' : parity (vertex (bankShift p (step i), u)) = true := by
      rw [← flip_bank, parity_flip, hvertex.2]
      rfl
    have hword : chosenParity (bankShift p (step i)).val u.val = false := by
      cases h : chosenParity (bankShift p (step i)).val u.val
      · rfl
      · have hfalse := (vertex_parity _ u).mpr h
        simp [hpar'] at hfalse
    simpa [oppositeAt, hword, hpar', readout, mask]
      using (oppositeAt_iff hr hb hchosen (bankShift p (step i)) u).symm
  have hd := regular_directions C hr hvertex.1
  rw [directions_count] at hd
  simp_rw [hf, ht, ← free_count, transverse_count] at hd
  simpa [hu] using beq_iff_eq.mpr hd

open Classical in
/-- A normalized complementary cycle at a mixed origin allows at most 110 chosen vertices. -/
theorem normalized_cycle_capacity {C D : Finset (Q 9)} (anchor : Anchor)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hline : finrank (ZMod 3) (shorten code (chosenSupport C false)) = 1)
    (hcycle : ∀ p : Fin 16,
      cubeBitVec 4 (BitVec.ofFin p) ∈ chosenSupport C false ↔ inCycle p.val = true)
    (hanchor : lift (fun _ => false) (cubeBitVec 4 0) ∈ bank D transverse false (cubeBitVec 4 0))
    (hmixed : ∀ (p : Fin 16) (u : Fin 32), inCycle p.val = true →
      vertex (p, u) ∈ D → parity (vertex (p, u)) = false → mixed anchor p.val = true)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D false 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C D false 2) :
    (C.filter fun x => parity x = false).card + (D.filter fun x => parity x = false).card ≤ 110 := by
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) : 2 ≤ hammingDist x y := by
    rw [hammingDist_comm]
    exact hsep y hy x hx
  have hfree' : ∀ T ∈ minimumDisplacements D C false 2, ¬ T ⊆ univ.map free := by
    rw [minimumDisplacements_swap_two]
    exact hfree
  obtain ⟨label, hnonzero, hsites⟩ :=
    exists_cycle_chosen_label hr hb hline hsep' hfree' hanchor hcycle
  have hchosen (p : Fin 16) (u : Fin 32) :
      (vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = false) ↔
        chosenAt label.val p.val u.val = true := by
    rw [← hsites p u, mem_bank]
    simp only [vertex_apply]
    rw [lift_transverse]
    simp
  exact chosen_card_add_le_110 hchosen
    (fun p u h => ((oppositeAt_iff hr hb hchosen p u).mp h).1)
    hmixed hsep hfree haxis hnonzero (chosenCubic_of_regular hr hb hchosen)

#print axioms oppositeAt_iff
#print axioms chosenCubic_of_regular
#print axioms normalized_cycle_capacity

end Q9CycleEncodedReadout
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
