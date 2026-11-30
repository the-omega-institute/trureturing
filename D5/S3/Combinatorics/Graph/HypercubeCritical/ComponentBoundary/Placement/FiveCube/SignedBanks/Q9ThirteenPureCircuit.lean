import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedPureCircuit

/-! Thirteen pure banks force a nonzero codeword in one pure colour support. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPureCircuit

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten mem_shorten)
open Q9ChosenBankTransport (chosenSupport)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TransverseSelfDual (code mem_code)
open Q9ModThreeTransverseCompression (exists_mod_three_transverse_eigenvector)
open Q9ModThreeRowCovariance (rowSupported_chosenSupport)
open Q9TransverseOverlap (inter_card_ne_one)
open Q9TwoMixedPureCircuit (pure_circuit_of_two_mixed)
open Q9ThreeMixedPureCircuit (pure_circuit_of_three_mixed)
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity

open Classical in
private theorem nonzero_shorten_of_occupied {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (h : (chosenSupport C b).Nonempty) :
    shorten code (chosenSupport C b) ≠ ⊥ := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨x, hx, hzero, hrow⟩ := exists_mod_three_transverse_eigenvector hr hb p hp
  have hmem : x ∈ shorten code (chosenSupport C b) :=
    mem_shorten.mpr ⟨(mem_code x).mpr hrow, hzero⟩
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact hx (congrFun hmem p)

open Classical in
/-- In the five-free-axis geometry, thirteen pure chosen banks and at least 129
chosen vertices force one pure colour set to support a nonzero transverse
Huang eigenvector modulo three. -/
theorem pure_circuit_of_thirteen_pure {R B : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements R B b 2, ¬ T ⊆ univ.map free)
    (hpure : (chosenSupport R b \ chosenSupport B b).card +
      (chosenSupport B b \ chosenSupport R b).card = 13)
    (hbig : 129 ≤ (R.filter fun x => parity x = b).card + (B.filter fun x => parity x = b).card) :
    shorten code (chosenSupport R b \ chosenSupport B b) ≠ ⊥ ∨
      shorten code (chosenSupport B b \ chosenSupport R b) ≠ ⊥ := by
  let S := chosenSupport R b
  let T := chosenSupport B b
  let M := S ∩ T
  have hpur : (S \ T).card + (T \ S).card = 13 := hpure
  have hs := card_sdiff_add_card_inter S T
  have ht := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at ht
  have htotal := card_union_add_card_inter S T
  have h16 : (univ : Finset (Q 4)).card = 16 := by decide
  have hcap : (S ∪ T).card ≤ 16 := (card_le_card (subset_univ _)).trans_eq h16
  have hcount : (S ∪ T).card = 13 + M.card := by
    change (S \ T).card + M.card = S.card at hs
    change (T \ S).card + M.card = T.card at ht
    change (S ∪ T).card + M.card = S.card + T.card at htotal
    omega
  have hne : M.card ≠ 1 :=
    inter_card_ne_one (rowSupported_chosenSupport hr hR) (rowSupported_chosenSupport hb hB)
  rcases (show M.card = 0 ∨ M.card = 2 ∨ M.card = 3 by omega) with h0 | h2 | h3
  · have hd : Disjoint S T := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
    by_cases hS : S.Nonempty
    · left
      change shorten code (S \ T) ≠ ⊥
      rw [sdiff_eq_self_of_disjoint hd]
      exact nonzero_shorten_of_occupied hr hR hS
    · have hS0 : S = ∅ := not_nonempty_iff_eq_empty.mp hS
      have hTc : T.card = 13 := by simpa [hS0] using hpur
      have hT : T.Nonempty := card_pos.mp (by omega)
      right
      change shorten code (T \ S) ≠ ⊥
      rw [sdiff_eq_self_of_disjoint hd.symm]
      exact nonzero_shorten_of_occupied hb hB hT
  · exact pure_circuit_of_two_mixed hr hb hR hB hsep hmask h2 hbig
  · have hcover : S ∪ T = univ :=
      eq_univ_of_card (S ∪ T) (by rw [← card_univ, hcount, h3, h16])
    exact pure_circuit_of_three_mixed hr hb hR hB hsep hmask hcover h3 hbig

#print axioms pure_circuit_of_thirteen_pure

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPureCircuit
