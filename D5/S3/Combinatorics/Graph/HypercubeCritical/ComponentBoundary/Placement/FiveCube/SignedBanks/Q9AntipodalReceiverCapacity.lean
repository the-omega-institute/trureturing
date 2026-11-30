/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9AntipodalReceiverCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-antipodal-receiver-capacity-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A translated antipodal receiver star leaves only pairs of unoccupied free directions. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase14Mixed
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorTripleTransport
import D5.S3.Combinatorics.Graph.HypercubeCritical.CubicFiftyFourReconstruction

/-! In a free five-cube, an occupied receiver with all three neighbours on
transverse axes excludes every free neighbour. A receiver together with
antipodal leaves therefore leaves room only at a family of two-subsets. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9AntipodalReceiverCapacity

open Finset
open scoped symmDiff
open BalancedCriticalSpectrum (Q IsBalanced flip)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9ChosenBankTransport (chosenSupport incoming lift transverse
  mem_chosenSupport_iff opposite_mem_iff_of_three_incoming)
open Q9TransverseEdgeProfile (bank mem_bank)
open private agreement hammingDist_eq_card_symmDiff from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBank
open private distance_parity from
  D5.S3.Combinatorics.Graph.HypercubeCritical.CubicFiftyFourReconstruction
open private hammingDist_lift from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase14Mixed

abbrev Word := Finset (Fin 5)

private def complementaryDisplacement (b : Word) : Word ≃ Word where
  toFun x := (x ∆ b)ᶜ
  invFun y := yᶜ ∆ b
  left_inv x := by simp [symmDiff_symmDiff_cancel_right]
  right_inv y := by simp [symmDiff_symmDiff_cancel_right]

private theorem allowed_displacement {x I : Word}
    (hI : I.Nonempty) (hx : Odd x.card) (hcenter : x.card ≠ 1)
    (hleaf : ∀ i ∈ I, (x ∆ ({i}ᶜ : Word)).card ≠ 1) :
    xᶜ ∈ (Iᶜ).powersetCard 2 := by
  have hbound : x.card ≤ 5 := by simpa using card_le_univ x
  obtain ⟨n, hn⟩ := hx
  have hthree : x.card = 3 := by
    have hnotfive : x.card ≠ 5 := by
      intro hfive
      have hfull : x = univ := (x.card_eq_iff_eq_univ).mp (by simpa using hfive)
      obtain ⟨i, hi⟩ := hI
      exact hleaf i hi (by
        rw [hfull]
        change #(⊤ ∆ ({i}ᶜ : Word)) = 1
        rw [top_symmDiff]
        change #(({i}ᶜ : Word)ᶜ) = 1
        rw [compl_compl, card_singleton])
    omega
  apply mem_powersetCard.mpr
  refine ⟨?_, by simp [card_compl, hthree]⟩
  apply compl_subset_compl.mpr
  intro i hi
  by_contra hxi
  have hsub : x ⊆ ({i}ᶜ : Word) := by
    intro j hj
    have hne : j ≠ i := fun h => hxi (h ▸ hj)
    simpa using hne
  apply hleaf i hi
  have hfour : ({i}ᶜ : Word).card = 4 := by simp [card_compl]
  rw [symmDiff_of_le hsub, card_sdiff_of_subset hsub, hfour, hthree]

/-- Translating by the centre and taking complements sends every available
chosen word injectively to a pair of unused directions. The hypotheses on
distances hold in a separated union of cubic components when the centre
and the designated leaves already have three transverse neighbours. -/
theorem card_le_choose {V : Finset Word} {b I : Word} (hI : I.Nonempty)
    (hparity : ∀ x ∈ V, Odd (x ∆ b).card)
    (hcenter : ∀ x ∈ V, (x ∆ b).card ≠ 1)
    (hleaf : ∀ x ∈ V, ∀ i ∈ I, (x ∆ (b ∆ ({i}ᶜ : Word))).card ≠ 1) :
    V.card ≤ (5 - I.card).choose 2 := by
  have hsub : V.map (complementaryDisplacement b).toEmbedding ⊆ (Iᶜ).powersetCard 2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    apply allowed_displacement hI (hparity x hx) (hcenter x hx)
    intro i hi
    simpa only [symmDiff_assoc] using hleaf x hx i hi
  have hcount := card_le_card hsub
  simpa only [card_map, card_powersetCard, card_compl, Fintype.card_fin] using hcount

private theorem agreement_center (a : Q 5) : agreement a a = (univ : Word) := by
  ext i
  simp [agreement]

private theorem free_card_le_choose {V : Finset (Q 5)} {a : Q 5} {I : Word} (hI : I.Nonempty)
    (hparity : ∀ x ∈ V, Odd (hammingDist x a))
    (hcenter : ∀ x ∈ V, hammingDist x a ≠ 1)
    (hleaf : ∀ x ∈ V, ∀ i ∈ I, hammingDist x ((agreement a).symm {i}) ≠ 1) :
    V.card ≤ (5 - I.card).choose 2 := by
  let W := V.map (agreement a).toEmbedding
  rw [← card_map (agreement a).toEmbedding]
  apply card_le_choose (V := W) (b := univ) hI
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    simpa only [Equiv.coe_toEmbedding, hammingDist_eq_card_symmDiff a, agreement_center]
      using hparity x hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    simpa only [Equiv.coe_toEmbedding, hammingDist_eq_card_symmDiff a, agreement_center]
      using hcenter x hx
  · intro y hy i hi
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    have hfull : (univ : Word) ∆ ({i}ᶜ : Word) = {i} := by
      change (⊤ : Word) ∆ {i}ᶜ = {i}
      rw [top_symmDiff]
      exact compl_compl _
    simpa only [Equiv.coe_toEmbedding, hammingDist_eq_card_symmDiff a, Equiv.apply_symm_apply,
      hfull] using hleaf x hx i hi

open Classical in
/-- If a three-source exterior bank receives a centre and leaves of its
antipodal star, the union's chosen words in that bank are bounded by the pairs
of directions outside the leaf index set. -/
theorem exterior_bank_card_le_choose {C D : Finset (Q 9)} {p : Q 4} {b : Bool}
    {V E : Finset (Q 5)} {a : Q 5} {I : Word} (hI : I.Nonempty)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hp : p ∉ chosenSupport C b)
    (hthree : (incoming (chosenSupport C b) p).card = 3)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hV : ∀ x ∈ V, lift x p ∈ C ∪ D ∧ parity (lift x p) = b)
    (hE : ∀ u ∈ E, parity (lift u p) = !b ∧
      ∀ j ∈ incoming (chosenSupport C b) p,
        lift u (flip p j) ∈ bank C transverse b (flip p j))
    (ha : a ∈ E) (hI_mem : ∀ i ∈ I, (agreement a).symm {i} ∈ E) :
    V.card ≤ (5 - I.card).choose 2 := by
  have hav (x : Q 5) (hx : x ∈ V) (u : Q 5) (hu : u ∈ E) :
      hammingDist x u ≠ 1 := by
    obtain ⟨hxu, hxb⟩ := hV x hx
    obtain ⟨hub, hin⟩ := hE u hu
    have hC : lift u p ∈ C := (mem_bank.mp
      ((opposite_mem_iff_of_three_incoming hr hb hp hthree u hub).mpr hin)).1
    rcases mem_union.mp hxu with hc | hd
    · exact (hp (mem_chosenSupport_iff.mpr ⟨x, hc, hxb⟩)).elim
    · have hdist := hsep _ hC _ hd
      rw [hammingDist_lift, hammingDist_comm u x] at hdist
      omega
  refine free_card_le_choose hI (fun x hx => ?_) (fun x hx => hav x hx a ha)
    (fun x hx i hi => hav x hx _ (hI_mem i hi))
  rw [Nat.odd_iff]
  have hpar := distance_parity (lift x p) (lift a p)
  rw [hammingDist_lift] at hpar
  have hxb := (hV x hx).2
  have hab := (hE a ha).1
  change parity (lift x p) = b at hxb
  change parity (lift a p) = !b at hab
  have hn : hammingDist x a % 2 ≠ 0 := by
    intro he
    have he' : parity (lift x p) = parity (lift a p) := hpar.mp he
    rw [hxb, hab] at he'
    cases b <;> simp at he'
  omega

#print axioms exterior_bank_card_le_choose

end Q9AntipodalReceiverCapacity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
