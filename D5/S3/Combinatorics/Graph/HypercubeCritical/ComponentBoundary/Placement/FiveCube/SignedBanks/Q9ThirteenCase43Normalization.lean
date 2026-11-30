/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase43Normalization
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case43-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The free translation of a common blue point confines both red fields to one star. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Factors
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCandidate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient

/-! Free translation and five-leaf red support in thirteen-pure Case 43 of
[Problem 2](https://arxiv.org/html/2610.09483v1#Thmproblem2). -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase43Normalization

open Finset
open BalancedCriticalSpectrum (Q IsSwitching)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize origin)
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff)
open Q9FiveCubeStarSupport (leaf)
open Q9FourteenPureCandidate (Candidate)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9ModThreeTransverseCompression (freeTwist)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ThirteenCase43Factors
  (blueSupport redSupport mixed redMode chosenField chosenField_ne_zero
    blue_chosen_mask red_chosen_fields)
open Q9TightDistanceTwoNormalized (normalize_minimumDisplacements)
open Q9TransverseEdgeProfile (bank mem_bank)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private normalize_center from
  D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private normalize_bank normalize_chosenSupport normalize_regular_balanced from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient
open private differingAxes mem_minimumDisplacements from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private normalize_hammingDist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactNormalized

local notation "𝔽₃" => ZMod 3
local notation "freeZero" => (fun _ : Fin 5 => false)

local instance : Fintype (BitVec 5) :=
  Fintype.ofEquiv (Fin 32) (BitVec.equivFin (m := 5)).toEquiv.symm

/-- Each mixed mask is even. Its even free words outside the five leaves
have distance zero or two from free zero in that bank. -/
private theorem even_off_star_distance :
    ∀ p ∈ mixed, ∀ u : BitVec 5,
      parity (lift (cubeBitVec 5 u) (cubeMask p)) = false →
      (∀ i, cubeBitVec 5 u ≠ leaf i) →
      (hammingDist (lift (cubeBitVec 5 u) (cubeMask p)) (lift freeZero (cubeMask p)) = 0 ∨
        hammingDist (lift (cubeBitVec 5 u) (cubeMask p)) (lift freeZero (cubeMask p)) = 2) ∧
      differingAxes (lift (cubeBitVec 5 u) (cubeMask p)) (lift freeZero (cubeMask p)) ⊆
        ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
  decide +kernel

private theorem no_off_star_contact {R B : Finset (Q 9)} (h : Candidate R B)
    {p : Mask} (hp : p ∈ mixed) {v : Q 5}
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
  have hshift : false + parity o = false := by
    rw [show parity o = false from hpar] <;> rfl
  have hproj (v : Q 9) : E v ∘ transverse = (Equiv.refl (Q 4)) (v ∘ transverse) := by
    funext i
    have ho' : o (transverse i) = false := by
      change (o ∘ transverse) i = false
      rw [show o ∘ transverse = cubeMask 0 from lift_transverse u (cubeMask 0)]
      have hz : ∀ j : Fin 4, cubeMask 0 j = false := by decide +kernel
      exact hz i
    change (v (transverse i) != o (transverse i)) = v (transverse i)
    rw [ho']
    cases v (transverse i) <;> rfl
  have hmap (S : Finset (Q 9)) : chosenSupport (S.map E.toEmbedding) false =
      chosenSupport S false := by
    have hm := normalize_chosenSupport σ o (Equiv.refl (Q 4)) hproj S false
    rw [hshift] at hm
    simpa [E, Finset.map_refl] using hm
  obtain ⟨hr, hbr⟩ := normalize_regular_balanced σ o h.regularR h.balancedR
  obtain ⟨hb, hbb⟩ := normalize_regular_balanced σ o h.regularB h.balancedB
  have hd : minimumDisplacements R' B' false 2 = minimumDisplacements R B false 2 := by
    have ht := normalize_minimumDisplacements σ o R B false 2
    rw [hshift] at ht
    have hm : (Finset.mapEmbedding σ.symm.toEmbedding).toEmbedding =
        Function.Embedding.refl (Finset (Fin 9)) := by
      apply Function.Embedding.ext
      intro s
      change s.map (Function.Embedding.refl _) = s
      exact Finset.map_refl
    simpa only [hm, Finset.map_refl] using ht
  have h' : Candidate R' B' := {
    regularR := hr
    regularB := hb
    balancedR := hbr
    balancedB := hbb
    largeR := by simpa only [R', Finset.card_map] using h.largeR
    largeB := by simpa only [B', Finset.card_map] using h.largeB
    total := by simpa only [R', B', Finset.card_map] using h.total
    sep := by
      intro r hr b hb
      obtain ⟨r0, hr0, rfl⟩ := Finset.mem_map.mp hr
      obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp hb
      change 2 ≤ hammingDist (normalize σ o r0) (normalize σ o b0)
      rw [normalize_hammingDist]
      exact h.sep r0 hr0 b0 hb0
    inside := hd.symm ▸ h.inside
    missing := hd.symm ▸ h.missing
  }
  have hR' : chosenSupport R' false = redSupport.map cubeMask.toEmbedding := (hmap R).trans hR
  have hB' : chosenSupport B' false = blueSupport.map cubeMask.toEmbedding := (hmap B).trans hB
  have hz : E o = lift freeZero (cubeMask 0) := by
    have horigin : origin = lift freeZero (cubeMask 0) := by decide +kernel
    exact (normalize_center σ o).trans horigin
  have hblue0 : lift freeZero (cubeMask 0) ∈ bank B' transverse false (cubeMask 0) := by
    have hbank := normalize_bank σ o (Equiv.refl (Q 4)) hproj B false (cubeMask 0)
    rw [hshift] at hbank
    change bank B' transverse false (cubeMask 0) =
        (bank B transverse false (cubeMask 0)).map E.toEmbedding at hbank
    rw [hbank]
    exact Finset.mem_map.mpr ⟨o, ho, hz⟩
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
    exact no_off_star_contact h' hp (hblue p hp) hoff
      ((chosenField_ne_zero hτ (cubeMask p) v).mp hn)
  have hstar (v : Q 5) (hoff : ∀ i, v ≠ leaf i) : x v = 0 ∧ y v = 0 := by
    have hx0 := hvanish 3 (by decide) v hoff
    rw [hx, neg_eq_zero] at hx0
    exact ⟨hx0, (hy v).symm.trans (hvanish 5 (by decide) v hoff)⟩
  refine ⟨o, ?_⟩
  exact ⟨ho, h', hR', hB', hblue, τ, x, y, hτ, hfield, hstar⟩

#print axioms normalize_to_common_star

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase43Normalization
