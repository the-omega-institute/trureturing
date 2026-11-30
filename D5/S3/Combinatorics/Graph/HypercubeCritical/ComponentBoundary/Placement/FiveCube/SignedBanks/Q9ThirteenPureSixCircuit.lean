import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixShellExclusion

/-! A pure six-bank circuit forces a larger opposing shortening in the
thirteen-pure branch, unless a smaller pure word already exists. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThirteenPureSixCircuit

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport transverse)
open Q9EightCircuitComplement (bankAction orbitBanks)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9MonochromaticProfiles (Mask)
open Q9SevenShellExclusion (pure_word_le_six)
open Q9SixPureComplement (small_opposition_star_or_two_mixed)
open Q9SixShellExclusion (six_orbit_capacity)
open Q9TransverseEigenSupport (support)
open Q9TransverseSelfDual (code)

set_option linter.style.longLine false
open private star from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureStarExclusion
open private star_word from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenPureSevenCircuit
open private translateTo translated_orbit pure_orbit_normalize minimal_pure_line_orbit
  from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SevenShellExclusion
open private smallShape small_opposing_shape from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixPureComplement
open private map_star from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9EightCircuitComplement
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
set_option linter.style.longLine true

local notation "𝔽₃" => ZMod 3

private theorem small_six_translate : ∀ i : Fin 6, (smallShape i).card = 6 →
    ∃ t : Mask, smallShape i = (orbitBanks 1 0).map
      (translateTo (Q9MonochromaticProfiles.cubeMask t)).toEmbedding := by
  decide +kernel

open Classical in
/-- At size 129, the colour opposite a pure six-bank orbit must occupy
at least eight banks if neither pure support contains a star. -/
theorem six_pure_forces_large_opposition {R B : Finset (Q 9)} {b : Bool} (a : Fin 384)
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hconn : ((hypercube 9).induce (B : Set (Q 9))).Connected)
    (hBn : (chosenSupport B b).Nonempty)
    (hsep : ∀ x ∈ B, ∀ y ∈ R, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements B R b 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements B R b 2)
    (hsix : orbitBanks 1 a ⊆ chosenSupport R b \ chosenSupport B b)
    (hpure : (chosenSupport R b \ chosenSupport B b).card +
      (chosenSupport B b \ chosenSupport R b).card = 13)
    (hstarsR : ∀ p, ¬ (star p : Finset (Q 4)) ⊆ chosenSupport R b \ chosenSupport B b)
    (hstarsB : ∀ p, ¬ (star p : Finset (Q 4)) ⊆ chosenSupport B b \ chosenSupport R b)
    (hbig : 129 ≤ (R.filter fun x => parity x = b).card + (B.filter fun x => parity x = b).card) :
    8 ≤ (chosenSupport B b).card := by
  by_contra! hsmall
  let A := bankAction a
  let R₀ := (chosenSupport R b).map A.symm.toEmbedding
  let B₀ := (chosenSupport B b).map A.symm.toEmbedding
  obtain ⟨hR₀, hB₀, hs, hcount, hnR, _⟩ :=
    pure_orbit_normalize 1 a hr hb hR hB hsix hpure hstarsR hstarsB
  change orbitBanks 1 0 ⊆ R₀ \ B₀ at hs
  have hsmall₀ : B₀.card ≤ 7 := by
    change ((chosenSupport B b).map A.symm.toEmbedding).card ≤ 7
    rw [card_map]
    omega
  have hnonempty : B₀.Nonempty := hBn.map
  have hrestore : B₀.map A.toEmbedding = chosenSupport B b := by
    ext q
    simp [B₀, mem_map_equiv]
  rcases small_opposition_star_or_two_mixed (A := R₀) (B := B₀)
      hR₀ hB₀ hnonempty hs hsmall₀ hcount hnR with
    ⟨p, hstar⟩ | ⟨hcard, hmixed⟩
  · have hBstar : chosenSupport B b = star (A p) := by
      rw [← hrestore, hstar, map_star a p]
    exact Q9PureStarExclusion.no_chosen_star hb hB hconn hBstar
  · have hsub : B₀ ⊆ (orbitBanks 1 0)ᶜ := fun q hq =>
      mem_compl.mpr (fun h => (mem_sdiff.mp (hs h)).2 hq)
    obtain ⟨i, hi⟩ := small_opposing_shape (B := B₀) hB₀ hnonempty hsub hsmall₀
    obtain ⟨t, ht⟩ := small_six_translate i (hi ▸ hcard)
    obtain ⟨j, hj⟩ := translated_orbit 1 a t
    have hBshape : chosenSupport B b = orbitBanks 1 j := by
      rw [← hrestore, hi, ht]
      exact hj
    have hmix : (chosenSupport R b ∩ chosenSupport B b).card = 2 := by
      change (((chosenSupport R b).map A.symm.toEmbedding) ∩
        ((chosenSupport B b).map A.symm.toEmbedding)).card = 2 at hmixed
      rw [← map_inter, card_map] at hmixed
      exact hmixed
    have hnew : (chosenSupport B b ∩ chosenSupport R b).card = 2 := by
      rwa [inter_comm]
    have hmissing : ∃ q : Q 4, q ∉ chosenSupport B b ∪ chosenSupport R b := by
      by_contra! hn
      have hfull : chosenSupport B b ∪ chosenSupport R b = univ := eq_univ_of_forall hn
      have hcardfull : (chosenSupport B b ∪ chosenSupport R b).card = 16 := by
        rw [hfull]
        decide +kernel
      have hcnt₁ := card_sdiff_add_card_inter (chosenSupport R b) (chosenSupport B b)
      have hcnt₂ := card_sdiff_add_card_inter (chosenSupport B b) (chosenSupport R b)
      have hcnt₃ := card_union_add_card_inter (chosenSupport B b) (chosenSupport R b)
      omega
    have hcap := six_orbit_capacity j hb hB hsep hfree haxis hBshape
      (card_pos.mp (by omega)) (by omega) hmissing
    omega

open Classical in
/-- The remaining thirteen-pure candidates have a pure word on at most five
banks, or a pure six-bank orbit against an opposing support of at least eight. -/
theorem small_pure_word_or_large_opposition {R B : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hcR : ((hypercube 9).induce (R : Set (Q 9))).Connected)
    (hcB : ((hypercube 9).induce (B : Set (Q 9))).Connected)
    (hRn : (chosenSupport R b).Nonempty) (hBn : (chosenSupport B b).Nonempty)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements R B b 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements R B b 2)
    (hpure : (chosenSupport R b \ chosenSupport B b).card +
      (chosenSupport B b \ chosenSupport R b).card = 13)
    (hbig : 129 ≤ (R.filter fun x => parity x = b).card + (B.filter fun x => parity x = b).card) :
    (∃ f : Q 4 → 𝔽₃, f ∈ code ∧ f ≠ 0 ∧ (support f).card ≤ 5 ∧
      (support f ⊆ chosenSupport R b \ chosenSupport B b ∨
        support f ⊆ chosenSupport B b \ chosenSupport R b)) ∨
    (∃ a : Fin 384, orbitBanks 1 a ⊆ chosenSupport R b \ chosenSupport B b ∧
      8 ≤ (chosenSupport B b).card) ∨
    (∃ a : Fin 384, orbitBanks 1 a ⊆ chosenSupport B b \ chosenSupport R b ∧
      8 ≤ (chosenSupport R b).card) := by
  by_cases h : ∃ f : Q 4 → 𝔽₃, f ∈ code ∧ f ≠ 0 ∧ (support f).card ≤ 5 ∧
      (support f ⊆ chosenSupport R b \ chosenSupport B b ∨
        support f ⊆ chosenSupport B b \ chosenSupport R b)
  · exact Or.inl h
  right
  have hmin (g : Q 4 → 𝔽₃) (hg : g ∈ code) (hg0 : g ≠ 0)
      (hs : support g ⊆ chosenSupport R b \ chosenSupport B b ∨
        support g ⊆ chosenSupport B b \ chosenSupport R b) : 6 ≤ (support g).card := by
    by_contra! hlt
    exact h ⟨g, hg, hg0, by omega, hs⟩
  have hnostar (p : Q 4) (hs : star p ⊆ chosenSupport R b \ chosenSupport B b ∨
      star p ⊆ chosenSupport B b \ chosenSupport R b) : False := by
    obtain ⟨hg, hg0, hsub, hle⟩ := star_word p
    have ht := hmin _ hg hg0 (hs.imp (hsub.trans ·) (hsub.trans ·))
    omega
  obtain ⟨f, hf, hf0, hle, hs⟩ :=
    pure_word_le_six hr hb hR hB hcR hcB hRn hBn hsep hfree haxis hpure hbig
  have hsize := le_antisymm hle (hmin f hf hf0 hs)
  have horbit {S : Finset (Q 4)} (hfS : support f ⊆ S)
      (hm : ∀ g : Q 4 → 𝔽₃, g ∈ code → g ≠ 0 → support g ⊆ S → 6 ≤ (support g).card) :
      ∃ a : Fin 384, orbitBanks 1 a ⊆ S := by
    obtain ⟨k, a, he⟩ := minimal_pure_line_orbit hf hf0 hfS
      (fun g hg hg0 hs => hsize ▸ hm g hg hg0 hs)
    have hc : (Q9TransverseEigenOrbits.representative k).card = 6 := by
      simpa only [he, orbitBanks, card_map] using hsize
    have hk : ∀ i : Fin 7, (Q9TransverseEigenOrbits.representative i).card = 6 → i = 1 := by
      decide +kernel
    exact ⟨a, (hk k hc) ▸ (he ▸ hfS)⟩
  rcases hs with hs | hs
  · obtain ⟨a, ha⟩ := horbit hs (fun g hg hg0 h => hmin g hg hg0 (Or.inl h))
    have hsep' (x : Q 9) (hx : x ∈ B) (y : Q 9) (hy : y ∈ R) : 2 ≤ hammingDist x y := by
      rw [hammingDist_comm]
      exact hsep y hy x hx
    have hswap := minimumDisplacements_swap_two R B b
    exact Or.inl ⟨a, ha, six_pure_forces_large_opposition a hr hb hR hB hcB hBn hsep'
      (hswap ▸ hfree) (hswap ▸ haxis) ha hpure
      (fun p h => hnostar p (Or.inl h)) (fun p h => hnostar p (Or.inr h)) hbig⟩
  · obtain ⟨a, ha⟩ := horbit hs (fun g hg hg0 h => hmin g hg hg0 (Or.inr h))
    exact Or.inr ⟨a, ha, six_pure_forces_large_opposition a hb hr hB hR hcR hRn hsep hfree
      haxis ha (by rwa [add_comm]) (fun p h => hnostar p (Or.inr h))
      (fun p h => hnostar p (Or.inl h)) (by rwa [add_comm])⟩

#print axioms six_pure_forces_large_opposition
#print axioms small_pure_word_or_large_opposition

end Q9ThirteenPureSixCircuit
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
