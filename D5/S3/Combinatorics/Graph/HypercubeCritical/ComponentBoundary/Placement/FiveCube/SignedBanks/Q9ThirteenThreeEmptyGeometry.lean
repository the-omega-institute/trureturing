/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenThreeEmptyGeometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-pure-three-empty-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Population and transverse actions exclude thirteen pure and three empty fibres. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FiveChosenSupportExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenThreeEmpty
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureExterior
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient

/-! Population forces an exterior receiver in each of three empty chosen
fibres, so the signed row obstruction applies to every transverse orbit. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThirteenThreeEmpty

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCubeComponentBoundary (regular_directions)
open Q9ChosenBankTransport (chosenSupport transverse opposite_bank_eq_empty_of_incoming_card_le_two)
open Q9TransverseEdgeProfile (bank)
open Q9EmptyChosenFibres (fibre_card_ge_three)
open Q9GeometricNumericalBridge (pureWords)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize origin)
open private exists_axis_permutation normalize_bank normalize_regular_balanced parity_origin from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient
open private normalize_hammingDist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactNormalized
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram
open private union_cubic from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9SignedContactCells
open private freeAxis freeAxis_cover from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar
open private incoming_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureExterior
open private union_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourProfile
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9FourteenPureIncidenceRows (incoming)
open Q9FifteenPureOrbitCover (ExteriorCondition)
open Q9ModThreeRowCovariance (RowSupported rowSupported_chosenSupport rowSupported_map_iff)
open Q9ThreeMixedMaskOrbits (representative exists_representative)
open private exterior_of_geometry from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureExclusion
open private liftMaskAction_flip transport_support map_compl from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureExclusion

open Classical in
private theorem has_receivers {C D : Finset (Q 9)} (b : Bool) {R B : Finset Mask}
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y) (hsize : 258 ≤ C.card + D.card)
    (hC : chosenSupport C b = R.map cubeMask.toEmbedding)
    (hD : chosenSupport D b = B.map cubeMask.toEmbedding) :
    Receivable (R ∪ B)ᶜ R B := by
  have hdisj : Disjoint C D := disjoint_left.mpr fun x hx hy => by
    simpa using hsep x hx x hy
  have hnoadj : ∀ x ∈ C, ∀ y ∈ D, ¬ (hypercube 9).Adj x y := by
    intro x hx y hy ha
    change hammingDist x y = 1 at ha
    have := hsep x hx y hy
    omega
  have hreg := union_cubic hnoadj hrC hrD
  have hbal := balanced_union hdisj hnoadj hbC hbD
  have horder : 258 ≤ (C ∪ D).card := by rwa [card_union_of_disjoint hdisj]
  intro p hp
  have hpR : p ∉ R := fun h => (mem_compl.mp hp) (mem_union_left _ h)
  have hpB : p ∉ B := fun h => (mem_compl.mp hp) (mem_union_right _ h)
  have hpc : cubeMask p ∉ chosenSupport C b := by simpa [hC] using hpR
  have hpd : cubeMask p ∉ chosenSupport D b := by simpa [hD] using hpB
  by_contra hn
  push Not at hn
  have hopC := opposite_bank_eq_empty_of_incoming_card_le_two hrC hpc (by
    rw [hC, incoming_card]
    omega)
  have hopD := opposite_bank_eq_empty_of_incoming_card_le_two hrD hpd (by
    rw [hD, incoming_card]
    omega)
  have hzeroC : bank C transverse b (cubeMask p) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    simpa [chosenSupport] using hpc
  have hzeroD : bank D transverse b (cubeMask p) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    simpa [chosenSupport] using hpd
  have hcap := fibre_card_ge_three (C ∪ D) b freeAxis transverse freeAxis_cover hbal
    (fun x hx => (regular_directions _ hreg hx).le) horder (cubeMask p)
  simp [union_bank, hopC, hopD, hzeroC, hzeroD] at hcap

private theorem incoming_image (F : Mask ≃ Mask) (π : Equiv.Perm (Fin 4))
    (hF : ∀ p i, F (maskFlip p i) = maskFlip (F p) (π i))
    (S : Finset Mask) (p : Mask) :
    incoming (S.map F.toEmbedding) (F p) = (incoming S p).map F.toEmbedding := by
  ext z
  obtain ⟨q, rfl⟩ := F.surjective z
  simp only [incoming, mem_filter, mem_map_equiv, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨hq, j, hj⟩
    obtain ⟨i, rfl⟩ := π.surjective j
    exact ⟨hq, i, F.injective ((hF p i).trans hj)⟩
  · rintro ⟨hq, i, rfl⟩
    exact ⟨hq, π i, (hF p i).symm⟩

private theorem exterior_image (F : Mask ≃ Mask) (π : Equiv.Perm (Fin 4))
    (hF : ∀ p i, F (maskFlip p i) = maskFlip (F p) (π i))
    {S : Finset Mask} (hS : ExteriorCondition S) :
    ExteriorCondition (S.map F.toEmbedding) := by
  intro p hp
  obtain ⟨q, rfl⟩ := F.surjective p
  have hq : q ∉ S := fun hq => hp (mem_map_equiv.mpr (by simpa only [Equiv.symm_apply_apply]))
  let A : Finset (Fin 4) := univ.filter fun i => maskFlip q i ∈ S
  have hmap : A.map π.toEmbedding =
      univ.filter fun i => maskFlip (F q) i ∈ S.map F.toEmbedding := by
    ext j
    obtain ⟨i, rfl⟩ := π.surjective j
    simp only [A, mem_map_equiv, Equiv.symm_apply_apply, mem_filter, mem_univ, true_and, ← hF]
  rw [← hmap, card_map]
  exact hS q hq

private theorem normalized {R B : Finset Mask} (E : Finset Mask)
    (hE : E.card = 3) (hcompl : R ∪ B = Eᶜ) (hdisj : Disjoint R B)
    (hlo : 6 ≤ R.card) (hhi : R.card ≤ 6)
    (hr : ExteriorCondition R) (hb : ExteriorCondition B)
    (hmR : RowSupported (R.map cubeMask.toEmbedding))
    (hmB : RowSupported (B.map cubeMask.toEmbedding)) (hrec : Receivable E R B) : False := by
  obtain ⟨k, F, π, hEF, hF⟩ := exists_representative hE
  let R' := R.map F.toEmbedding
  let B' := B.map F.toEmbedding
  have hcompl' : R' ∪ B' = univ \ representative k := by
    change R.map F.toEmbedding ∪ B.map F.toEmbedding = _
    rw [← map_union, hcompl, compl_eq_univ_sdiff, map_compl, hEF]
  have hsub : R' ⊆ univ \ representative k := hcompl' ▸ subset_union_left
  have hdisj' : Disjoint R' B' := (disjoint_map F.toEmbedding).mpr hdisj
  have hB' : B' = (univ \ representative k) \ R' := by
    rw [← hcompl', union_sdiff_distrib]
    simp [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj'.symm]
  have hr' := exterior_image F π hF hr
  have hb' := exterior_image F π hF hb
  have hmR' := (rowSupported_map_iff _ _ (liftMaskAction_flip F π hF) _).mpr hmR
  have hmB' := (rowSupported_map_iff _ _ (liftMaskAction_flip F π hF) _).mpr hmB
  rw [transport_support] at hmR' hmB'
  have hrecv' : Receivable (representative k) R' B' := by
    intro p hp
    obtain ⟨q, rfl⟩ := F.surjective p
    have hq : q ∈ E := by
      rw [← hEF, mem_map_equiv, Equiv.symm_apply_apply] at hp
      exact hp
    simp only [R', B', incoming_image F π hF, card_map]
    exact hrec q hq
  change ExteriorCondition B' at hb'
  rw [hB'] at hb' hrecv'
  change RowSupported (B'.map cubeMask.toEmbedding) at hmB'
  rw [hB'] at hmB'
  exact not_receivable k hsub (by simpa [R'] using (show R.card = 6 by omega))
    hr' hb' hmR' hmB' hrecv'

open Classical in
/-- Two separated balanced cubic components of total order 258 cannot have
thirteen occupied chosen banks of a fixed parity with disjoint colour supports.
The four transverse coordinates are the last four axes. -/
theorem no_three_empty {C D : Finset (Q 9)} (b : Bool)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hlargeC : 66 ≤ C.card) (hlargeD : 66 ≤ D.card) (hsize : 258 ≤ C.card + D.card)
    {R B : Finset Mask} (hC : chosenSupport C b = R.map cubeMask.toEmbedding)
    (hD : chosenSupport D b = B.map cubeMask.toEmbedding)
    (hdisj : Disjoint R B) (hE : (R ∪ B)ᶜ.card = 3) : False := by
  let E := (R ∪ B)ᶜ
  have hU : R ∪ B = Eᶜ := by simp [E]
  have hrec := has_receivers b hrC hrD hbC hbD hsep hsize hC hD
  have hloR := Q9FiveChosenSupportExclusion.six_le_chosenSupport_card b hrC hbC hlargeC
  have hloB := Q9FiveChosenSupportExclusion.six_le_chosenSupport_card b hrD hbD hlargeD
  rw [hC, card_map] at hloR
  rw [hD, card_map] at hloB
  have hsum := card_union_of_disjoint hdisj
  have hcomp := card_compl (R ∪ B)
  rw [Fintype.card_fin, hE, hsum] at hcomp
  have hr := exterior_of_geometry hrC hbC hC
  have hb := exterior_of_geometry hrD hbD hD
  have hmR := rowSupported_chosenSupport (b := b) hrC hbC
  have hmB := rowSupported_chosenSupport (b := b) hrD hbD
  rw [hC] at hmR
  rw [hD] at hmB
  rcases le_total R.card B.card with hle | hle
  · exact normalized E hE hU hdisj hloR (by omega) hr hb hmR hmB hrec
  · exact normalized E hE ((union_comm _ _).trans hU) hdisj.symm hloB (by omega)
      hb hr hmB hmR (fun p hp => (hrec p hp).symm)

open Classical in
/-- Thirteen pure chosen banks and three empty chosen banks cannot coexist
for any choice of four transverse coordinates in a separated union of
balanced cubic components of combined order at least 258. -/
theorem no_thirteen_pure_three_empty {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hlargeC : 66 ≤ C.card) (hlargeD : 66 ≤ D.card) (hsize : 258 ≤ C.card + D.card)
    (hP : (pureWords C D b g).card = 13)
    (hE : ((univ : Finset (Q 4)).filter fun p => bank (C ∪ D) g b p = ∅).card = 3) :
    False := by
  let P := pureWords C D b g
  let E : Finset (Q 4) := univ.filter fun p => bank (C ∪ D) g b p = ∅
  have hd : Disjoint P E := by
    rw [disjoint_left]
    intro p hp he
    simp only [E, mem_filter, mem_univ, true_and, union_bank, union_eq_empty] at he
    simp only [P, pureWords, mem_filter, mem_univ, true_and, he.1, he.2,
      Finset.not_nonempty_empty, false_and, and_false, or_false] at hp
  have hcount := card_union_of_disjoint hd
  have hall : P ∪ E = univ := by
    apply (card_eq_iff_eq_univ _).mp
    rw [hcount, show P.card = 13 from hP, show E.card = 3 from hE]
    simp
  obtain ⟨σ, _, _, _, hσ⟩ := exists_axis_permutation e g hcover
    (mem_map.mpr ⟨0, mem_univ _, rfl⟩) (mem_map.mpr ⟨1, mem_univ _, rfl⟩)
    (e.injective.ne (by decide : (0 : Fin 5) ≠ 1))
  let N := normalize σ origin
  let C' := C.map N.toEmbedding
  let D' := D.map N.toEmbedding
  have hproj (x : Q 9) : N x ∘ transverse = (Equiv.refl (Q 4)) (x ∘ g) := by
    funext i
    change (x (σ (transverse i)) != false) = x (g i)
    rw [hσ]
    cases x (g i) <;> rfl
  have hbank (S : Finset (Q 9)) (p : Q 4) :
      bank (S.map N.toEmbedding) transverse b p = (bank S g b p).map N.toEmbedding := by
    have hpar : b + false = b := by cases b <;> rfl
    simpa only [N, parity_origin, hpar, Equiv.refl_apply] using
      normalize_bank σ origin (Equiv.refl (Q 4)) hproj S b p
  obtain ⟨hrC', hbC'⟩ := normalize_regular_balanced σ origin hrC hbC
  obtain ⟨hrD', hbD'⟩ := normalize_regular_balanced σ origin hrD hbD
  have hsep' : ∀ x ∈ C', ∀ y ∈ D', 2 ≤ hammingDist x y := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact (normalize_hammingDist σ origin u v).symm ▸ hsep u hu v hv
  let R := (chosenSupport C' b).map cubeMask.symm.toEmbedding
  let B := (chosenSupport D' b).map cubeMask.symm.toEmbedding
  have hR : chosenSupport C' b = R.map cubeMask.toEmbedding := by
    ext p
    simp [R]
  have hB : chosenSupport D' b = B.map cubeMask.toEmbedding := by
    ext p
    simp [B]
  have hmemR (p : Mask) : p ∈ R ↔ (bank C g b (cubeMask p)).Nonempty := by
    simp [R, chosenSupport, C', hbank]
  have hmemB (p : Mask) : p ∈ B ↔ (bank D g b (cubeMask p)).Nonempty := by
    simp [B, chosenSupport, D', hbank]
  have hdisj : Disjoint R B := by
    refine disjoint_left.mpr fun p hpR hpB => ?_
    have hm : cubeMask p ∈ P ∪ E := by rw [hall]; exact mem_univ _
    rw [hmemR] at hpR
    rw [hmemB] at hpB
    have hnC := nonempty_iff_ne_empty.mp hpR
    have hnD := nonempty_iff_ne_empty.mp hpB
    simp [P, E, pureWords, union_bank, union_eq_empty, hnC, hnD] at hm
  have hE' : (R ∪ B)ᶜ = E.map cubeMask.symm.toEmbedding := by
    ext p
    simp [E, union_bank, union_eq_empty, hmemR, hmemB, ← not_nonempty_iff_eq_empty]
  exact no_three_empty b hrC' hrD' hbC' hbD' hsep'
    (by simpa [C'] using hlargeC) (by simpa [D'] using hlargeD)
    (by simpa [C', D'] using hsize) hR hB hdisj
    (by rw [hE', card_map]; exact hE)

#print axioms no_thirteen_pure_three_empty

end Q9ThirteenThreeEmpty
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
