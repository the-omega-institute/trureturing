/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9SixteenPureExclusion
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The 258-point balanced cubic candidate cannot have sixteen pure transverse banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureShape
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureCases
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseActionGeometry

/-! Exclude the fully pure transverse layout of the five-free-axis candidate. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureExclusion

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
local notation "flip" => BalancedCriticalSpectrum.flip
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ChosenBankTransport (chosenSupport)
open Q9ChosenSquareOrbitCapacity (NoChosenContact)
open Q9TransverseActionGeometry (extend shiftParity transport noChosenContact_comm)
open Q9SixteenPureCases (excluded no_excluded relabel_remaining)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

private def liftMaskAction (E : Mask ≃ Mask) : Q 4 ≃ Q 4 :=
  (cubeMask.symm.trans E).trans cubeMask

private theorem liftMaskAction_flip (E : Mask ≃ Mask) (π : Equiv.Perm (Fin 4))
    (hE : ∀ p i, E (maskFlip p i) = maskFlip (E p) (π i)) :
    ∀ p i, liftMaskAction E (flip p i) = flip (liftMaskAction E p) (π i) := by
  intro p i
  obtain ⟨q, rfl⟩ := cubeMask.surjective p
  simp only [← decode_flip, liftMaskAction, Equiv.trans_apply, Equiv.symm_apply_apply, hE]

private theorem transport_support (E : Mask ≃ Mask) (S : Finset Mask) :
    (S.map cubeMask.toEmbedding).map (liftMaskAction E).toEmbedding =
      (S.map E.toEmbedding).map cubeMask.toEmbedding := by
  simp only [map_map]
  congr 1
  ext p
  simp [liftMaskAction]

private theorem map_compl (E : Mask ≃ Mask) (S : Finset Mask) :
    (univ \ S).map E.toEmbedding = univ \ S.map E.toEmbedding := by
  ext p
  simp

open Classical in
private theorem no_residual {R B : Finset (Q 9)} {top : Bool} {P : Finset Mask}
    (hP : P ∈ Q9SixteenPureModularRepresentatives.remaining)
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced R)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3) (hd : IsBalanced B)
    (hR : chosenSupport R top = P.map cubeMask.toEmbedding)
    (hB : chosenSupport B top = (univ \ P).map cubeMask.toEmbedding)
    (hcontact : NoChosenContact R B top)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, ¬ (hypercube 9).Adj x y)
    (hlargeR : 66 ≤ R.card) (hlargeB : 66 ≤ B.card) (hsize : R.card + B.card = 258) :
    False := by
  obtain ⟨i, E, π, swap, hE, hRi⟩ := relabel_remaining hP
  obtain ⟨hr', hs', hcardR, hcardB, _, _, ⟨hrreg, hrbal⟩, ⟨hsreg, hsbal⟩, hsep', hcontact'⟩ :=
    transport (liftMaskAction_flip E π hE) top hr hs hb hd hsep hcontact
  rw [hR, transport_support] at hr'
  rw [hB, transport_support] at hs'
  have hrlarge : 66 ≤ (R.map (extend (liftMaskAction E)).toEmbedding).card := by
    rw [hcardR]
    exact hlargeR
  have hslarge : 66 ≤ (B.map (extend (liftMaskAction E)).toEmbedding).card := by
    rw [hcardB]
    exact hlargeB
  cases swap
  · simp only [Bool.false_eq_true, ite_false] at hRi
    rw [hRi] at hr'
    rw [map_compl, hRi] at hs'
    exact no_excluded i hrreg hrbal hsreg hsbal hr' hs' hcontact' hsep' hrlarge (by omega)
  · simp only [ite_true] at hRi
    rw [hRi] at hs'
    have hh : P.map E.toEmbedding = univ \ excluded i := by rw [← hRi, map_compl, Finset.sdiff_sdiff_eq_self (subset_univ _)]
    rw [hh] at hr'
    exact no_excluded i hsreg hsbal hrreg hrbal hs' hr'
      (noChosenContact_comm.mp hcontact') (fun x hx y hy ha => hsep' y hy x hx ha.symm)
      hslarge (by omega)

open Classical in
private theorem no_normalized {R B : Finset (Q 9)} {top : Bool} {S : Finset Mask}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced R)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3) (hd : IsBalanced B)
    (hR : chosenSupport R top = S.map cubeMask.toEmbedding)
    (hB : chosenSupport B top = (univ \ S).map cubeMask.toEmbedding)
    (h0 : (0 : Mask) ∉ S) (hlo : 5 ≤ S.card) (hhi : S.card ≤ 11)
    (hcontact : NoChosenContact R B top)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, ¬ (hypercube 9).Adj x y)
    (hlargeR : 66 ≤ R.card) (hlargeB : 66 ≤ B.card) (hsize : R.card + B.card = 258) :
    False := by
  obtain ⟨P, E, π, swap, hP, hE, hS⟩ :=
    Q9SixteenPureShape.normalized_candidate hr hb hs hd hR hB h0 hlo hhi
  have hE' : ∀ p i, E.symm (maskFlip p i) = maskFlip (E.symm p) (π.symm i) := by
    intro p i
    apply E.injective
    rw [Equiv.apply_symm_apply, hE, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨hr', hs', hcardR, hcardB, _, _, ⟨hrreg, hrbal⟩, ⟨hsreg, hsbal⟩, hsep', hcontact'⟩ :=
    transport (liftMaskAction_flip E.symm π.symm hE') top hr hs hb hd hsep hcontact
  rw [hR, transport_support] at hr'
  rw [hB, transport_support, map_compl] at hs'
  have hmap : S.map E.symm.toEmbedding = if swap then univ \ P else P := by
    rw [hS, map_map]
    simp
  rw [hmap] at hr' hs'
  cases swap
  · simp only [Bool.false_eq_true, ite_false] at hr' hs'
    exact no_residual hP hrreg hrbal hsreg hsbal hr' hs' hcontact' hsep'
      (by omega) (by omega) (by omega)
  · simp only [ite_true, Finset.sdiff_sdiff_eq_self (subset_univ _)] at hr' hs'
    exact no_residual hP hsreg hsbal hrreg hrbal hs' hr' (noChosenContact_comm.mp hcontact')
      (fun x hx y hy ha => hsep' y hy x hx ha.symm) (by omega) (by omega) (by omega)

open Classical in
/-- All sixteen transverse banks cannot be pure in the 258-vertex five-axis candidate. -/
theorem no_fully_pure {R B : Finset (Q 9)} {top : Bool} {S : Finset Mask}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced R)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3) (hd : IsBalanced B)
    (hR : chosenSupport R top = S.map cubeMask.toEmbedding)
    (hB : chosenSupport B top = (univ \ S).map cubeMask.toEmbedding)
    (hcontact : NoChosenContact R B top)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, ¬ (hypercube 9).Adj x y)
    (hlargeR : 66 ≤ R.card) (hlargeB : 66 ≤ B.card) (hsize : R.card + B.card = 258) :
    False := by
  have hlo := Q9FiveChosenSupportExclusion.six_le_chosenSupport_card top hr hb hlargeR
  have hhi := Q9FiveChosenSupportExclusion.six_le_chosenSupport_card top hs hd hlargeB
  rw [hR, card_map] at hlo
  rw [hB, card_map, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin] at hhi
  have hcs : (univ \ S : Finset Mask).card = 16 - S.card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  by_cases h0 : (0 : Mask) ∈ S
  · have h0' : (0 : Mask) ∉ univ \ S := by simp [h0]
    have hR' : chosenSupport R top = (univ \ (univ \ S)).map cubeMask.toEmbedding := by
      rw [Finset.sdiff_sdiff_eq_self (subset_univ _), hR]
    exact no_normalized hs hd hr hb hB hR' h0' (by omega) (by omega)
      (noChosenContact_comm.mp hcontact) (fun x hx y hy ha => hsep y hy x hx ha.symm)
      hlargeB hlargeR (by omega)
  · exact no_normalized hr hb hs hd hR hB h0 (by omega) (by omega) hcontact hsep
      hlargeR hlargeB hsize

#print axioms no_fully_pure

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureExclusion
