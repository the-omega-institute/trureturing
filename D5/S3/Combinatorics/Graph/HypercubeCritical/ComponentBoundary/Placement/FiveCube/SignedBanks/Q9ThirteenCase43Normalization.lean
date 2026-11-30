/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase43Normalization
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case43-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The free translation of a common blue point confines both red fields to one star. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Factors
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9EvenBankZeroTranslation
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FiveCubeStarSupport

/-! Free translation and five-leaf red support in thirteen-pure Case 43 of
[Problem 2](https://arxiv.org/html/2610.09483v1#Thmproblem2). -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase43Normalization

open Finset
open BalancedCriticalSpectrum (Q IsSwitching)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize)
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff)
open Q9FiveCubeStarSupport (leaf)
open Q9FourteenPureCandidate (Candidate)
open Q9IsotropicHuang (parity)
open Q9ModThreeTransverseCompression (freeTwist)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ThirteenCase43Factors
  (blueSupport redSupport mixed redMode chosenField chosenField_ne_zero
    blue_chosen_mask red_chosen_fields)
open Q9EvenBankZeroTranslation (candidate_at_even_bank_zero)
open Q9TransverseEdgeProfile (bank mem_bank)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private differingAxes mem_minimumDisplacements from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

local notation "𝔽₃" => ZMod 3
local notation "freeZero" => (fun _ : Fin 5 => false)

local instance : Fintype (BitVec 5) :=
  Fintype.ofEquiv (Fin 32) (BitVec.equivFin (m := 5)).toEquiv.symm

/-- Each mixed mask is even. Its even free words outside the five leaves
have distance zero or two from free zero in that bank. -/
private theorem even_off_star_distance :
    ∀ (p : Mask), cubeParity (cubeMask p) = false → ∀ u : BitVec 5,
      parity (lift (cubeBitVec 5 u) (cubeMask p)) = false →
      (∀ i, cubeBitVec 5 u ≠ leaf i) →
      (hammingDist (lift (cubeBitVec 5 u) (cubeMask p)) (lift freeZero (cubeMask p)) = 0 ∨
        hammingDist (lift (cubeBitVec 5 u) (cubeMask p)) (lift freeZero (cubeMask p)) = 2) ∧
      differingAxes (lift (cubeBitVec 5 u) (cubeMask p)) (lift freeZero (cubeMask p)) ⊆
        ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
  decide +kernel

private theorem no_off_star_contact {R B : Finset (Q 9)} (h : Candidate R B)
    {p : Mask} (hp : cubeParity (cubeMask p) = false) {v : Q 5}
    (hb : lift freeZero (cubeMask p) ∈ bank B transverse false (cubeMask p))
    (hoff : ∀ i, v ≠ leaf i)
    (hr : lift v (cubeMask p) ∈ bank R transverse false (cubeMask p)) : False := by
  obtain ⟨u, rfl⟩ := (cubeBitVec 5).surjective v
  obtain ⟨hr, hpar, _⟩ := mem_bank.mp hr
  have hb' := (mem_bank.mp hb).1
  obtain ⟨hd, haxes⟩ := even_off_star_distance p hp u hpar hoff
  rcases hd with hd | hd
  · have hsep := h.sep _ hr _ hb'
    omega
  · exact h.inside _ (mem_minimumDisplacements.mpr
      ⟨_, hr, _, hb', hpar, hd, rfl⟩) haxes

open Classical in
/-- Translate a chosen bank-zero blue point to the origin. In the translated
Case 43 pair, free zero belongs to every mixed blue bank and both red parameter
fields are supported on the five leaves of the all-ones word. -/
theorem normalize_to_common_star {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = redSupport.map cubeMask.toEmbedding)
    (hB : chosenSupport B false = blueSupport.map cubeMask.toEmbedding) :
    ∃ o : Q 9,
      let E := normalize (Equiv.refl (Fin 9)) o
      let R' := R.map E.toEmbedding
      let B' := B.map E.toEmbedding
      o ∈ bank B transverse false (cubeMask 0) ∧
      Candidate R' B' ∧
      chosenSupport R' false = redSupport.map cubeMask.toEmbedding ∧
      chosenSupport B' false = blueSupport.map cubeMask.toEmbedding ∧
      (∀ p ∈ mixed, lift freeZero (cubeMask p) ∈ bank B' transverse false (cubeMask p)) ∧
      ∃ (τ : Q 9 → ℝ) (x y : Q 5 → 𝔽₃),
        IsSwitching R' τ ∧
        (∀ p : Mask, chosenField R' τ (cubeMask p) =
          if cubeParity (cubeMask p) then freeTwist (fun v => redMode (x v) (y v) p)
          else fun v => redMode (x v) (y v) p) ∧
        ∀ v, (∀ i, v ≠ leaf i) → x v = 0 ∧ y v = 0 := by
  have hzero : cubeMask 0 ∈ chosenSupport B false := by
    rw [hB]
    exact Finset.mem_map.mpr ⟨0, by decide, rfl⟩
  obtain ⟨u, hu, hpar⟩ := mem_chosenSupport_iff.mp hzero
  let o := lift u (cubeMask 0)
  let σ := Equiv.refl (Fin 9)
  let E := normalize σ o
  let R' := R.map E.toEmbedding
  let B' := B.map E.toEmbedding
  have ho : o ∈ bank B transverse false (cubeMask 0) :=
    mem_bank.mpr ⟨hu, hpar, lift_transverse u (cubeMask 0)⟩
  obtain ⟨h', hmap, hblue0⟩ := candidate_at_even_bank_zero h ho
  have hR' : chosenSupport R' false = redSupport.map cubeMask.toEmbedding := (hmap R).trans hR
  have hB' : chosenSupport B' false = blueSupport.map cubeMask.toEmbedding := (hmap B).trans hB
  obtain ⟨f, _, hf⟩ := blue_chosen_mask h'.regularB h'.balancedB hB'
  have hf0 : f freeZero ≠ 0 := (hf 0 (by decide) freeZero).mp hblue0
  have hblue (p : Mask) (hp : p ∈ mixed) :
      lift freeZero (cubeMask p) ∈ bank B' transverse false (cubeMask p) :=
    (hf p hp freeZero).mpr hf0
  obtain ⟨τ, hτ⟩ := h'.balancedR
  obtain ⟨x, y, hfield⟩ := red_chosen_fields h'.regularR hτ hR'
  have hx (v : Q 5) : chosenField R' τ (cubeMask 3) v = -x v := by
    have h₃ := congrFun (hfield 3) v
    simp only [show cubeParity (cubeMask 3) = false by decide, Bool.false_eq_true, ite_false] at h₃
    exact h₃.trans (by rfl)
  have hy (v : Q 5) : chosenField R' τ (cubeMask 5) v = y v := by
    have h₅ := congrFun (hfield 5) v
    simp only [show cubeParity (cubeMask 5) = false by decide, Bool.false_eq_true, ite_false] at h₅
    exact h₅.trans (by rfl)
  have hvanish (p : Mask) (hp : p ∈ mixed) (v : Q 5) (hoff : ∀ i, v ≠ leaf i) :
      chosenField R' τ (cubeMask p) v = 0 := by
    by_contra hn
    have hpar : ∀ p ∈ mixed, cubeParity (cubeMask p) = false := by decide +kernel
    exact no_off_star_contact h' (hpar p hp) (hblue p hp) hoff
      ((chosenField_ne_zero hτ (cubeMask p) v).mp hn)
  have hstar (v : Q 5) (hoff : ∀ i, v ≠ leaf i) : x v = 0 ∧ y v = 0 := by
    have hx0 := hvanish 3 (by decide) v hoff
    rw [hx, neg_eq_zero] at hx0
    exact ⟨hx0, (hy v).symm.trans (hvanish 5 (by decide) v hoff)⟩
  refine ⟨o, ?_⟩
  exact ⟨ho, h', hR', hB', hblue, τ, x, y, hτ, hfield, hstar⟩

#print axioms normalize_to_common_star

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase43Normalization
