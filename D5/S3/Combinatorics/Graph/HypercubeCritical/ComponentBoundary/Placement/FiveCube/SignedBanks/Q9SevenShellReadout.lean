import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SevenShellCapacity

/-! A seven-bank shell leaves at most 125 chosen vertices across the two colours.
The unsigned adjacency parity reconstructs the opposite side, including its
vertices in banks outside the seven chosen banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SevenShellReadout

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced flip)
open BalancedCubeComponentBoundary (directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten)
open Q9ChosenBankTransport (chosenSupport lift transverse)
open Q9CycleContactCapacity (vertex vertex_apply)
open Q9CycleShellCapacity (Label chosenParity chosenFreeMask freeSteps transverseSteps
  freePairSteps oddBits shellCoeff freeRow)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9SevenShellCapacity (inSeven chosenAt allowedAt chosenAtOn oppositeAtOn chosenDegreeOn
  allowedAtOn allowedWithDegree neighborCount capacity_le_125)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9TransverseSelfDual (code)

set_option linter.style.longLine false
open private bankShift freeShift vertex_parity dist_shift axes_shift shift_bank_zero
  shift_free_zero free_contact transverse_contact free_pair_contact count_range free_parity
  transverse_parity from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleContactCapacity
open private step directions_count parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleEncodedReadout
open private chosenFreeMask_bit freeWord_parity bankWord_parity shellCoeff_lt freeRow_lt
  cast_ne_zero from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9RankOneAnchoredShell
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private mem_minimumDisplacements from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private balanced_neighbour_parity indicator from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9DescendingEdgeParity
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
set_option linter.style.longLine true

private theorem chosenParity_flip_free (p : Fin 16) (u : Fin 32) (i : Fin 5) :
    chosenParity p.val (freeShift u (step i)).val = !chosenParity p.val u.val := by
  have hi : (step i).val ∈ freeSteps := by revert i; decide +kernel
  rw [chosenParity, free_parity u (step i) hi]
  cases hp : oddBits 4 p.val <;> cases hu : oddBits 5 u.val <;>
    simp [chosenParity, hp, hu]

private theorem chosenParity_flip_bank (p : Fin 16) (u : Fin 32) (i : Fin 4) :
    chosenParity (bankShift p (step i)).val u.val = !chosenParity p.val u.val := by
  have hi : (step i).val ∈ transverseSteps := by revert i; decide +kernel
  rw [chosenParity, transverse_parity p (step i) hi]
  cases hp : oddBits 4 p.val <;> cases hu : oddBits 5 u.val <;>
    simp [chosenParity, hp, hu]

private theorem count_free_steps (f : Nat → Bool) :
    freeSteps.countP f = ∑ i : Fin 5, if f (step i : Fin 32).val then 1 else 0 := by
  simp [freeSteps, List.countP_cons, Fin.sum_univ_succ, step]
  omega

private theorem count_transverse_steps (f : Nat → Bool) :
    transverseSteps.countP f = ∑ i : Fin 4, if f (step i : Fin 16).val then 1 else 0 := by
  simp [transverseSteps, List.countP_cons, Fin.sum_univ_succ, step]
  omega

private theorem encoded_row (f : Nat → Nat → Bool) (p : Fin 16) (u : Fin 32) :
    (∑ i : Fin 5, if f p.val (freeShift u (step i)).val then 1 else 0) +
      (∑ i : Fin 4, if f (bankShift p (step i)).val u.val then 1 else 0) =
      neighborCount f p.val u.val := by
  exact congrArg₂ Nat.add
    (count_free_steps (fun t => f p.val (u.val ^^^ t))).symm
    (count_transverse_steps (fun s => f (p.val ^^^ s) u.val)).symm

section Readout

variable {C D : Finset (Q 9)} {banks : Nat → Bool} {label : Label}
  (hchosen : ∀ (p : Fin 16) (u : Fin 32), chosenAtOn banks label.val p.val u.val = true ↔
    vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = false)

include hchosen in
open Classical in
private theorem opposite_iff
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (p : Fin 16) (u : Fin 32) :
    oppositeAtOn banks label.val p.val u.val = true ↔
      vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = true := by
  by_cases hp : parity (vertex (p, u)) = false
  · simp [oppositeAtOn, hp, (vertex_parity p u).mp hp]
  have ht := Bool.eq_true_of_not_eq_false hp
  have hword : chosenParity p.val u.val = false :=
    Bool.eq_false_iff.mpr (fun h => hp ((vertex_parity p u).mpr h))
  have hf (i : Fin 5) : vertex (p, freeShift u (step i)) ∈ C ↔
      chosenAtOn banks label.val p.val (freeShift u (step i)).val = true := by
    have hpar := (vertex_parity p (freeShift u (step i))).mpr
      (by rw [chosenParity_flip_free p u i, hword]; rfl)
    simp [hchosen, hpar]
  have hg (i : Fin 4) : vertex (bankShift p (step i), u) ∈ C ↔
      chosenAtOn banks label.val (bankShift p (step i)).val u.val = true := by
    have hpar := (vertex_parity (bankShift p (step i)) u).mpr
      (by rw [chosenParity_flip_bank p u i, hword]; rfl)
    simp [hchosen, hpar]
  have hrow := balanced_neighbour_parity hr hb (vertex (p, u))
  rw [directions_count] at hrow
  simp_rw [hf, hg] at hrow
  rw [encoded_row (chosenAtOn banks label.val) p u] at hrow
  let n := neighborCount (chosenAtOn banks label.val) p.val u.val
  have hrow' : (n : ZMod 2) = indicator C (vertex (p, u)) := hrow
  simp only [oppositeAtOn, hword, Bool.not_false, Bool.true_and, ht, and_true, beq_iff_eq]
  change n % 2 = 1 ↔ vertex (p, u) ∈ C
  by_cases hc : vertex (p, u) ∈ C
  · have hcast : (n : ZMod 2) = 1 := by simpa [indicator, hc] using hrow'
    simp only [hc, iff_true]
    exact Nat.odd_iff.mp (ZMod.natCast_eq_one_iff_odd.mp hcast)
  · have hcast : (n : ZMod 2) = 0 := by simpa [indicator, hc] using hrow'
    have he : Even n := ZMod.natCast_eq_zero_iff_even.mp hcast
    simp only [hc, iff_false]
    exact fun h => (Nat.not_odd_iff_even.mpr he) (Nat.odd_iff.mpr h)

include hchosen in
open Classical in
private theorem chosen_degree_eq_three
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (p : Fin 16) (u : Fin 32)
    (h : chosenAtOn banks label.val p.val u.val = true) :
    chosenDegreeOn banks label.val p.val u.val = 3 := by
  obtain ⟨hc, hp⟩ := (hchosen p u).mp h
  have hword := (vertex_parity p u).mp hp
  have hf (i : Fin 5) : vertex (p, freeShift u (step i)) ∈ C ↔
      oppositeAtOn banks label.val p.val (freeShift u (step i)).val = true := by
    have hpar : parity (vertex (p, freeShift u (step i))) = true := by
      apply Bool.eq_true_of_not_eq_false
      rw [vertex_parity, chosenParity_flip_free p u i, hword]
      decide
    simp [opposite_iff hchosen hr hb, hpar]
  have hg (i : Fin 4) : vertex (bankShift p (step i), u) ∈ C ↔
      oppositeAtOn banks label.val (bankShift p (step i)).val u.val = true := by
    have hpar : parity (vertex (bankShift p (step i), u)) = true := by
      apply Bool.eq_true_of_not_eq_false
      rw [vertex_parity, chosenParity_flip_bank p u i, hword]
      decide
    simp [opposite_iff hchosen hr hb, hpar]
  have hd := regular_directions C hr hc
  rw [directions_count] at hd
  simp_rw [hf, hg] at hd
  rw [encoded_row (oppositeAtOn banks label.val) p u] at hd
  exact hd

include hchosen in
open Classical in
private theorem allowed_of_mem
    (hopposite : ∀ (p : Fin 16) (u : Fin 32), oppositeAtOn banks label.val p.val u.val = true →
      vertex (p, u) ∈ C)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D false 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C D false 2)
    {p : Fin 16} {u : Fin 32}
    (hD : vertex (p, u) ∈ D) (hpar : parity (vertex (p, u)) = false) :
    allowedAtOn banks label.val p.val u.val = true := by
  have separate (q : Fin 16) (v : Fin 32) (hd : hammingDist (vertex (q, v)) (vertex (p, u)) < 2) :
      vertex (q, v) ∉ C := fun hc => (Nat.not_le_of_lt hd) (hsep _ hc _ hD)
  have h0 : chosenAtOn banks label.val p.val u.val = false := Bool.eq_false_iff.mpr
    (fun hx => separate p u (by simp) ((hchosen p u).mp hx).1)
  have h1 : freeSteps.any (fun t => oppositeAtOn banks label.val p.val (u.val ^^^ t)) = false := by
    apply List.any_eq_false.mpr
    intro t ht
    have hlt : t < 32 := by simp [freeSteps] at ht; omega
    let v : Fin 32 := ⟨t, hlt⟩
    intro hx
    have hd := dist_shift p 0 u v
    rw [shift_bank_zero, free_contact v ht] at hd
    exact separate p (freeShift u v) (by omega) (hopposite p (freeShift u v) hx)
  have h2 : transverseSteps.any
      (fun s => oppositeAtOn banks label.val (p.val ^^^ s) u.val) = false := by
    apply List.any_eq_false.mpr
    intro s hs
    have hlt : s < 16 := by simp [transverseSteps] at hs; omega
    let q : Fin 16 := ⟨s, hlt⟩
    intro hx
    have hd := dist_shift p q u 0
    rw [shift_free_zero, (transverse_contact q hs).1] at hd
    exact separate (bankShift p q) u (by omega) (hopposite (bankShift p q) u hx)
  have h3 : freePairSteps.any (fun t => chosenAtOn banks label.val p.val (u.val ^^^ t)) = false := by
    apply List.any_eq_false.mpr
    intro t ht
    have hlt : t < 32 := by simp [freePairSteps] at ht; omega
    let v : Fin 32 := ⟨t, hlt⟩
    intro hx
    obtain ⟨hc, hp⟩ := (hchosen p (freeShift u v)).mp hx
    obtain ⟨hd, hs⟩ := free_pair_contact v ht
    have hdist := (dist_shift p 0 u v).trans hd
    have haxes := axes_shift p 0 u v
    rw [shift_bank_zero] at hdist haxes
    exact hfree _ (mem_minimumDisplacements.mpr ⟨_, hc, _, hD, hp, hdist, haxes⟩) hs
  have h4 : transverseSteps.any
      (fun s => chosenAtOn banks label.val (p.val ^^^ s) (u.val ^^^ 1)) = false := by
    apply List.any_eq_false.mpr
    intro s hs
    have hlt : s < 16 := by simp [transverseSteps] at hs; omega
    let q : Fin 16 := ⟨s, hlt⟩
    intro hx
    obtain ⟨hc, hp⟩ := (hchosen (bankShift p q) (freeShift u 1)).mp hx
    obtain ⟨_, hd, i, hi⟩ := transverse_contact q hs
    exact haxis i (hi ▸ mem_minimumDisplacements.mpr
      ⟨_, hc, _, hD, hp, (dist_shift p q u 1).trans hd, axes_shift p q u 1⟩)
  have hd : chosenDegreeOn banks label.val p.val u.val = 0 := by
    unfold chosenDegreeOn neighborCount
    have hf : freeSteps.countP (fun t => oppositeAtOn banks label.val p.val (u.val ^^^ t)) = 0 :=
      List.countP_eq_zero.mpr (fun t ht ht' => by simpa [ht'] using (List.any_eq_false.mp h1 t ht))
    have hg : transverseSteps.countP (fun s => oppositeAtOn banks label.val (p.val ^^^ s) u.val) = 0 :=
      List.countP_eq_zero.mpr (fun s hs hs' => by simpa [hs'] using (List.any_eq_false.mp h2 s hs))
    rw [hf, hg]
  simp [allowedAtOn, allowedWithDegree, (vertex_parity p u).mp hpar, h0, hd, h3, h4]

end Readout

private def packedVertex : Fin 512 ≃ Q 9 :=
  (finProdFinEquiv (m := 16) (n := 32)).symm.trans vertex

private theorem packedVertex_apply (x : Fin 512) :
    packedVertex x = vertex (⟨x.val / 32, by omega⟩, ⟨x.val % 32, by omega⟩) := rfl

private def decoded (test : Nat → Nat → Bool) : Finset (Q 9) :=
  (univ.filter fun x : Fin 512 => test (x.val / 32) (x.val % 32) = true).map
    packedVertex.toEmbedding

private theorem decoded_card (f : Nat → Nat → Bool) :
    (decoded f).card = (List.range 512).countP (fun x => f (x / 32) (x % 32)) := by
  rw [decoded, card_map, card_filter, count_range]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
-- Transport the two fiber cardinalities through the packed vertex equivalence.
open Classical in
/-- The graph's chosen occupancy is bounded by the unrestricted shell capacity. -/
theorem chosen_card_add_le_125 {C D : Finset (Q 9)} {a : Fin 7} {label : Label}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hchosen : ∀ (p : Fin 16) (u : Fin 32), chosenAt a label.val p.val u.val = true ↔
      vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = false)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D false 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C D false 2)
    (hne : label.val ≠ 0) :
    (C.filter fun x => parity x = false).card +
      (D.filter fun x => parity x = false).card ≤ 125 := by
  have hC : C.filter (fun x => parity x = false) = decoded (chosenAt a label.val) := by
    ext x
    obtain ⟨v, rfl⟩ := packedVertex.surjective x
    rw [decoded, mem_map_equiv, packedVertex.symm_apply_apply]
    simp only [mem_filter, mem_univ, true_and, packedVertex_apply]
    exact (hchosen _ _).symm
  have hD : D.filter (fun x => parity x = false) ⊆ decoded (allowedAt a label.val) := by
    intro x hx
    obtain ⟨v, rfl⟩ := packedVertex.surjective x
    rw [decoded, mem_map_equiv, packedVertex.symm_apply_apply]
    simp only [mem_filter, mem_univ, true_and]
    obtain ⟨hd, hp⟩ := mem_filter.mp hx
    let p : Fin 16 := ⟨v.val / 32, by omega⟩
    let u : Fin 32 := ⟨v.val % 32, by omega⟩
    have he : packedVertex v = vertex (p, u) := packedVertex_apply v
    have hD' : vertex (p, u) ∈ D := he ▸ hd
    have hp' : parity (vertex (p, u)) = false := he ▸ hp
    have hO (p : Fin 16) (u : Fin 32) (h : oppositeAtOn (inSeven a) label.val p.val u.val = true) :
        vertex (p, u) ∈ C := ((opposite_iff (banks := inSeven a) hchosen hr hb p u).mp h).1
    exact allowed_of_mem (banks := inSeven a) (label := label) (p := p) (u := u)
      hchosen hO hsep hfree haxis hD' hp'
  calc
    _ ≤ (decoded (chosenAt a label.val)).card + (decoded (allowedAt a label.val)).card :=
      hC ▸ Nat.add_le_add_left (card_le_card hD) _
    _ ≤ 125 := by
      rw [decoded_card, decoded_card]
      exact capacity_le_125 a label hne (chosen_degree_eq_three (banks := inSeven a) hchosen hr hb)

open Classical in
private theorem normalized_shell_label {C D : Finset (Q 9)} {banks : Nat → Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hline : finrank (ZMod 3) (shorten code (chosenSupport C false)) = 1)
    (hsupport : ∀ p : Fin 16, cubeBitVec 4 (BitVec.ofFin p) ∈ chosenSupport C false ↔
      banks p.val = true)
    (hzero : banks 0 = true)
    (hanchor : lift (fun _ => false) (cubeBitVec 4 0) ∈ bank D transverse false (cubeBitVec 4 0))
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D false 2, ¬ T ⊆ univ.map free) : ∃ label : Label, label.val ≠ 0 ∧ ∀ (p : Fin 16) (u : Fin 32),
      chosenAtOn banks label.val p.val u.val = true ↔
        vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = false := by
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) : 2 ≤ hammingDist x y := by
    rw [hammingDist_comm]
    exact hsep y hy x hx
  have hfree' : ∀ T ∈ minimumDisplacements D C false 2, ¬ T ⊆ univ.map free :=
    minimumDisplacements_swap_two C D false ▸ hfree
  have hp0 : cubeParity (cubeBitVec 4 (0 : BitVec 4)) = false := by decide +kernel
  obtain ⟨label, hne, hsites⟩ := Q9RankOneAnchoredShell.exists_anchored_shell_label hr hb
    hline hsep' hfree' hanchor ((hsupport 0).mpr hzero)
  refine ⟨label, hne, fun p u => ?_⟩
  have hs := hsites (cubeBitVec 4 (BitVec.ofFin p)) u
  rw [hp0, hsupport, mem_bank, lift_transverse, ← vertex_apply] at hs
  by_cases hpar : parity (vertex (p, u)) = false
  · have hp := (vertex_parity p u).mp hpar
    have hEq : oddBits 4 p.val = oddBits 5 u.val := beq_iff_eq.mp hp
    have hb := bankWord_parity p
    change oddBits 4 p.val = cubeParity (cubeBitVec 4 (BitVec.ofFin p)) at hb
    rw [← hb, hEq] at hs
    simp only [hpar, and_true] at hs
    rw [chosenAtOn, hp, Bool.and_true, chosenFreeMask_bit]
    change (banks p.val && (if oddBits 5 u.val then freeRow label.val u.val != 0
      else shellCoeff label.val u.val != 0)) = true ↔
        vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = false
    cases hu : oddBits 5 u.val
    · simpa [hu, hpar, cast_ne_zero (shellCoeff_lt label.val u.val)] using hs.symm
    · simpa [hu, hpar, cast_ne_zero (freeRow_lt label.val u.val)] using hs.symm
  · have hfalse := Bool.eq_false_iff.mpr (fun h => hpar ((vertex_parity p u).mpr h))
    simp [chosenAtOn, hfalse, hpar]

open Classical in
/-- Translate the shell to the mixed vertex, using the same five ternary digits
for all seven banks. -/
theorem normalized_seven_capacity {C D : Finset (Q 9)} (a : Fin 7)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hline : finrank (ZMod 3) (shorten code (chosenSupport C false)) = 1)
    (hseven : ∀ p : Fin 16, cubeBitVec 4 (BitVec.ofFin p) ∈ chosenSupport C false ↔
      inSeven a p.val = true)
    (hanchor : lift (fun _ => false) (cubeBitVec 4 0) ∈ bank D transverse false (cubeBitVec 4 0))
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D false 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C D false 2) :
    (C.filter fun x => parity x = false).card +
      (D.filter fun x => parity x = false).card ≤ 125 := by
  have hzero : ∀ j : Fin 7, inSeven j 0 = true := by decide +kernel
  obtain ⟨label, hne, hchosen⟩ :=
    normalized_shell_label hr hb hline hseven (hzero a) hanchor hsep hfree
  exact chosen_card_add_le_125 (a := a) hr hb hchosen hsep hfree haxis hne

#print axioms chosen_card_add_le_125
#print axioms normalized_seven_capacity

end Q9SevenShellReadout
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
