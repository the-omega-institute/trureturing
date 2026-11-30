import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleExclusion

/-! Excluding the complementary cycle shortens the necessary pure codeword. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThirteenPureSevenCircuit

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten mem_shorten)
open Q9ChosenBankTransport (chosenSupport transverse)
open Q9CycleAnchorNormalization (complementBanks_five_map)
open Q9CycleExclusion (cycle_orbit_capacity)
open Q9EightCircuitComplement (eight_line_orbit orbitBanks bankAction)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TransverseEigenSupport (support)
open Q9TransverseSelfDual (code mem_code)
open Q9ThirteenPureComplement (small_pure_line_of_thirteen_pure)
open private mem_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenSupport
open private chosenSupport_eq_complementBanks complement_five_eq four_pure_star
  complement_three_is_star complementBanks_subset from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9EightCircuitComplement
open private starWord starWord_fixed starWord_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureCircuitComplement
open private star from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureStarExclusion
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter

local notation "𝔽₃" => ZMod 3

open Classical in
private theorem star_word (p : Q 4) :
    starWord p ∈ code ∧ starWord p ≠ 0 ∧ support (starWord p) ⊆ star p ∧
      (support (starWord p)).card ≤ 5 := by
  have hs : support (starWord p) = star p := by
    ext q
    exact mem_support.trans (starWord_support p q)
  refine ⟨(mem_code _).mpr (starWord_fixed p), ?_, hs.le, ?_⟩
  · intro h
    exact (starWord_support p p).mpr (mem_insert_self _ _) (congrFun h p)
  · rw [hs]
    change (insert p (univ.image (BalancedCriticalSpectrum.flip p))).card ≤ 5
    have h := card_image_le (s := (univ : Finset (Fin 4)))
      (f := BalancedCriticalSpectrum.flip p)
    have hi := card_insert_le (a := p) (s := univ.image (BalancedCriticalSpectrum.flip p))
    simp at h
    omega

set_option maxHeartbeats 800000 in
open Classical in
private theorem shorten_pure_line {R B : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hBn : (chosenSupport B b).Nonempty)
    (hsep : ∀ x ∈ B, ∀ y ∈ R, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements B R b 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements B R b 2)
    (hpure : (chosenSupport R b \ chosenSupport B b).card +
      (chosenSupport B b \ chosenSupport R b).card = 13)
    (hbig : 129 ≤ (R.filter fun x => parity x = b).card + (B.filter fun x => parity x = b).card)
    (S : Finset (Q 4)) (hS : S ⊆ chosenSupport R b \ chosenSupport B b)
    (hsize : S.card ≤ 8) (hline : finrank 𝔽₃ (shorten code S) = 1)
    (hnostar : S.card = 8 → ∀ p : Q 4, ¬ star p ⊆ Sᶜ) :
    ∃ f : Q 4 → 𝔽₃, f ∈ code ∧ f ≠ 0 ∧
      support f ⊆ chosenSupport R b \ chosenSupport B b ∧ (support f).card ≤ 7 := by
  have hnonzero : shorten code S ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by rw [hline])
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff (shorten code S)).mp hnonzero
  have ⟨hfc, hfzero⟩ := mem_shorten.mp hf
  have hsub : support f ⊆ S := by
    intro q hq
    by_contra hn
    exact (mem_support.mp hq) (hfzero q hn)
  by_cases hsmall : (support f).card ≤ 7
  · exact ⟨f, hfc, hf0, hsub.trans hS, hsmall⟩
  have hcard := card_le_card hsub
  have heq : support f = S := eq_of_subset_of_card_le hsub (by omega)
  have h8 : (support f).card = 8 := by omega
  obtain ⟨k, a, hk, horbit⟩ := eight_line_orbit hfc h8 (heq.symm ▸ hline)
  have horbit' : S = orbitBanks k a := heq.symm.trans horbit
  have hsubset : chosenSupport B b ⊆ (orbitBanks k a)ᶜ := by
    intro p hp
    exact mem_compl.mpr (fun h => (mem_sdiff.mp (hS (horbit'.symm ▸ h))).2 hp)
  have heqB := chosenSupport_eq_complementBanks hb hB hBn a hk (horbit' ▸ hline) hsubset
  rcases hk with rfl | rfl | rfl
  · have hn := hnostar (heq ▸ h8)
    have hstar : star (bankAction a (Q9MonochromaticProfiles.cubeMask 15)) ⊆ Sᶜ := by
      rw [horbit', ← complement_three_is_star]
      exact complementBanks_subset a
    exact False.elim (hn _ hstar)
  · obtain ⟨p, hp⟩ := four_pure_star a (horbit' ▸ hS) heqB hpure
      (Q9TransverseOverlap.no_single_mixed b hr hb hR hB)
    obtain ⟨hc, hn, hs, hcard⟩ := star_word p
    exact ⟨starWord p, hc, hn, hs.trans hp, by omega⟩
  · have hcompl : orbitBanks 5 a = (chosenSupport B b)ᶜ := by
      rw [heqB, complement_five_eq, compl_compl]
    have hpR : chosenSupport R b \ chosenSupport B b = orbitBanks 5 a := by
      refine le_antisymm ?_ (horbit' ▸ hS)
      rw [hcompl]
      exact fun _ hp => mem_compl.mpr (mem_sdiff.mp hp).2
    have hcover : chosenSupport B b ∪ chosenSupport R b = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases hp : p ∈ chosenSupport B b
      · exact mem_union_left _ hp
      · have ht : p ∈ chosenSupport R b \ chosenSupport B b :=
          (hpR.trans hcompl).symm ▸ mem_compl.mpr hp
        exact mem_union_right _ (mem_sdiff.mp ht).1
    have hsizeB : (chosenSupport B b).card = 8 := by
      rw [heqB, complementBanks_five_map, card_map]
      decide +kernel
    have hsum := card_sdiff_add_card_inter (chosenSupport B b) (chosenSupport R b)
    rw [hsizeB] at hsum
    rw [hpR, ← horbit', ← heq, h8] at hpure
    have hcap := cycle_orbit_capacity a hb hr hB hR hsep hfree haxis
      (heqB.trans (complementBanks_five_map a)) hcover (by omega)
    omega

open Classical in
/-- A thirteen-pure candidate with at least 129 chosen vertices forces a
nonzero pure Huang codeword on at most seven transverse banks. -/
theorem pure_word_le_seven {R B : Finset (Q 9)} {b : Bool}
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
    ∃ f : Q 4 → 𝔽₃, f ∈ code ∧ f ≠ 0 ∧ (support f).card ≤ 7 ∧
      (support f ⊆ chosenSupport R b \ chosenSupport B b ∨
       support f ⊆ chosenSupport B b \ chosenSupport R b) := by
  obtain ⟨S, hS, _, hsize, hline, hnostar⟩ :=
    small_pure_line_of_thirteen_pure hr hb hR hB hcR hcB hRn hBn hsep hfree hpure hbig
  rcases hS with hS | hS
  · have hsep' : ∀ x ∈ B, ∀ y ∈ R, 2 ≤ hammingDist x y :=
      fun x hx y hy => hammingDist_comm y x ▸ hsep y hy x hx
    have hswap := minimumDisplacements_swap_two B R b
    obtain ⟨f, hf, hne, hp, hc⟩ := shorten_pure_line hr hb hR hB hBn hsep'
      (hswap ▸ hfree) (hswap ▸ haxis) hpure hbig S hS hsize hline hnostar
    exact ⟨f, hf, hne, hc, Or.inl hp⟩
  · obtain ⟨f, hf, hne, hp, hc⟩ := shorten_pure_line hb hr hB hR hRn hsep hfree haxis
      (by omega) (by omega) S hS hsize hline hnostar
    exact ⟨f, hf, hne, hc, Or.inr hp⟩

#print axioms pure_word_le_seven

end Q9ThirteenPureSevenCircuit
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
