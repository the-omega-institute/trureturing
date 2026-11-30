import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureStarExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TwoMixedPureCircuit

/-! Complementary shortening converts an eight-bank line into an obstruction
when its complementary line is a star. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureCircuitComplement

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening
open Q9ChosenBankTransport (chosenSupport)
open Q9ModThreeRowCovariance (huangRow)
open Q9ModThreeTransverseCompression (exists_mod_three_transverse_eigenvector)
open Q9TransverseSelfDual (code mem_code paritySign paritySign_ne_zero)
open Q9PureStarExclusion (no_chosen_star)
open private star from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureStarExclusion
open private self_dual finrank_code from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TwoMixedPureCircuit

local notation "𝔽₃" => ZMod 3

private def starWord (p q : Q 4) : 𝔽₃ :=
  (if q = p then 1 else 0) + huangRow (fun s => if s = p then 1 else 0) q

private theorem starWord_fixed : ∀ p q : Q 4, huangRow (starWord p) q = starWord p q := by
  decide +kernel

private theorem starWord_support : ∀ p q : Q 4, starWord p q ≠ 0 ↔ q ∈ star p := by
  decide +kernel

open Classical in
/-- An eight-bank shortened line with a complementary star excludes a
connected balanced cubic component occupying chosen banks in the complement. -/
theorem no_connected_complement_of_eight_line {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hc : ((hypercube 9).induce (C : Set (Q 9))).Connected)
    (hChosen : (chosenSupport C b).Nonempty)
    (S : Finset (Q 4)) (hcard : S.card = 8) (hline : finrank 𝔽₃ (shorten code S) = 1)
    (hstar : insert p (univ.image (BalancedCriticalSpectrum.flip p)) ⊆ Sᶜ)
    (hsep : chosenSupport C b ⊆ Sᶜ) : False := by
  let W := shorten code Sᶜ
  have hd := finrank_shorten_add_finrank_eq_card_add_finrank_shorten_compl
    paritySign paritySign_ne_zero code self_dual S
  rw [hline, finrank_code, hcard] at hd
  have hW : finrank 𝔽₃ W = 1 := by
    change 1 + 8 = 8 + finrank 𝔽₃ W at hd
    omega
  let z : W := ⟨starWord p, mem_shorten.mpr
    ⟨(mem_code _).mpr (starWord_fixed p), fun q hq => by
      by_contra hne
      exact hq (hstar ((starWord_support p q).mp hne))⟩⟩
  have hz : z ≠ 0 := by
    intro h
    have hval := congrArg (fun t : W => t.val p) h
    exact ((starWord_support p p).mpr (mem_insert_self _ _)) hval
  have hsource (q : Q 4) (hq : q ∈ chosenSupport C b) :
      ∃ f : Q 4 → 𝔽₃, f q ≠ 0 ∧ (∀ s ∉ chosenSupport C b, f s = 0) ∧
        ∀ s, f s ≠ 0 ↔ s ∈ star p := by
    obtain ⟨f, hf, hzero, hrow⟩ := exists_mod_three_transverse_eigenvector hr hb q hq
    let v : W := ⟨f, mem_shorten.mpr
      ⟨(mem_code _).mpr hrow, fun s hs => hzero s (fun hm => hs (hsep hm))⟩⟩
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp hW v
    have hr' (s : Q 4) : a * starWord p s = f s :=
      congrArg (fun t : W => t.val s) ha
    have ha' : a ≠ 0 := by
      intro h
      exact hf (by simpa [h] using (hr' q).symm)
    exact ⟨f, hf, hzero, fun s => by
      rw [← hr' s, mul_ne_zero_iff, and_iff_right ha', starWord_support]⟩
  have hsupp : chosenSupport C b = star p := by
    apply le_antisymm
    · intro q hq
      obtain ⟨f, hf, _, h⟩ := hsource q hq
      exact (h q).mp hf
    · obtain ⟨q, hq⟩ := hChosen
      obtain ⟨f, _, hzero, h⟩ := hsource q hq
      intro s hs
      by_contra hn
      exact ((h s).mpr hs) (hzero s hn)
  exact no_chosen_star hr hb hc hsupp

#print axioms no_connected_complement_of_eight_line

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureCircuitComplement
