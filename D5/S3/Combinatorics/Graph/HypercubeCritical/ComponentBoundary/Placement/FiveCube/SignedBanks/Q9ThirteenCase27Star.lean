/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase27Star
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case27-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common free translation confines the two red fields to the five leaves. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27Factors
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Normalization
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27LeafProfiles

/-! The synchronized mixed blue banks confine both Case 27 fields to the five-leaf star. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27Factors

open Finset
open BalancedCriticalSpectrum (Q IsSwitching)
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff)
open Q9EvenBankZeroTranslation (candidate_at_even_bank_zero)
open Q9FiveCubeStarSupport (leaf)
open Q9FourteenPureCandidate (Candidate)
open Q9ModThreeTransverseCompression (freeTwist)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ThirteenCase43Factors (chosenField chosenField_ne_zero)
open Q9TransverseEdgeProfile (bank mem_bank)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private lift_transverse from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private no_off_star_contact from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Normalization

local notation "𝔽₃" => ZMod 3
local notation "freeZero" => (fun _ : Fin 5 => false)

open Classical in
/-- Normalize a common blue word and preserve both exact transverse supports. -/
theorem case27_common_star {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = redSupport.map cubeMask.toEmbedding)
    (hB : chosenSupport B false = blueSupport.map cubeMask.toEmbedding) :
    ∃ R' B' : Finset (Q 9),
      Candidate R' B' ∧
      chosenSupport R' false = redSupport.map cubeMask.toEmbedding ∧
      chosenSupport B' false = blueSupport.map cubeMask.toEmbedding ∧
      (∀ p ∈ mixed, lift freeZero (cubeMask p) ∈ bank B' transverse false (cubeMask p)) ∧
      ∃ (τ : Q 9 → ℝ) (x y : Q 5 → 𝔽₃),
        IsSwitching R' τ ∧
        (∀ p : Mask, chosenField R' τ (cubeMask p) =
          if cubeParity (cubeMask p) then freeTwist (fun u => redMode (x u) (y u) p)
          else fun u => redMode (x u) (y u) p) ∧
        ∀ u, (∀ i, u ≠ leaf i) → x u = 0 ∧ y u = 0 := by
  have hb0 : cubeMask 0 ∈ chosenSupport B false := by
    rw [hB]
    exact mem_map.mpr ⟨0, by decide, rfl⟩
  obtain ⟨u, hmem, hpar⟩ := mem_chosenSupport_iff.mp hb0
  let o := lift u (cubeMask 0)
  let E := normalize (Equiv.refl (Fin 9)) o
  let R' := R.map E.toEmbedding
  let B' := B.map E.toEmbedding
  have ho : o ∈ bank B transverse false (cubeMask 0) :=
    mem_bank.mpr ⟨hmem, hpar, lift_transverse u (cubeMask 0)⟩
  obtain ⟨h', hmap, hz⟩ := candidate_at_even_bank_zero h ho
  have hR' := (hmap R).trans hR
  have hB' := (hmap B).trans hB
  obtain ⟨f, _, hf⟩ := blue_chosen_mask h'.regularB h'.balancedB hB'
  have hblue (p : Mask) (hp : p ∈ mixed) :
      lift freeZero (cubeMask p) ∈ bank B' transverse false (cubeMask p) :=
    (hf p hp freeZero).mpr ((hf 0 (by decide) freeZero).mp hz)
  obtain ⟨τ, hs⟩ := h'.balancedR
  obtain ⟨x, y, hmode⟩ := red_chosen_fields h'.regularR hs hR'
  have hvanish (p : Mask) (hp : p ∈ mixed) (v : Q 5) (hoff : ∀ i, v ≠ leaf i) :
      chosenField R' τ (cubeMask p) v = 0 := by
    by_contra hne
    have ht : ∀ q ∈ mixed, cubeParity (cubeMask q) = false := by decide +kernel
    exact no_off_star_contact h' (ht p hp) (hblue p hp) hoff
      ((chosenField_ne_zero hs (cubeMask p) v).mp hne)
  refine ⟨R', B', h', hR', hB', hblue, τ, x, y, hs, hmode, ?_⟩
  intro v hv
  have hx := congrFun (hmode 3) v
  have hy := congrFun (hmode 12) v
  simp only [show cubeParity (cubeMask 3) = false by decide, Bool.false_eq_true, ite_false] at hx
  simp only [show cubeParity (cubeMask 12) = false by decide, Bool.false_eq_true, ite_false] at hy
  have hx' : chosenField R' τ (cubeMask 3) v = x v := hx.trans (by rfl)
  have hy' : chosenField R' τ (cubeMask 12) v = -y v := hy.trans (by rfl)
  exact ⟨hx'.symm.trans (hvanish 3 (by decide) v hv),
    neg_eq_zero.mp (hy'.symm.trans (hvanish 12 (by decide) v hv))⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27Factors
