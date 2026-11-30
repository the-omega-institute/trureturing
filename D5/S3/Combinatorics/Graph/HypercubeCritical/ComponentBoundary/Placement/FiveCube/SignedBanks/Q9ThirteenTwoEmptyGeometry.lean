import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenTwoEmpty
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenThreeEmptyGeometry

/-! The one mixed and two empty banks are a distinguished triple of the
transverse cube. Transport its two colour supports and the receiver condition
under a single cube action. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThirteenTwoEmpty

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ModThreeRowCovariance (RowSupported rowSupported_chosenSupport rowSupported_map_iff)
open Q9FifteenPureOrbitCover (ExteriorCondition)
open Q9ThreeMixedMaskOrbits (representative exists_representative)
open Q9ThirteenThreeEmpty (Receivable)
open private incoming_image exterior_image has_receivers from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenThreeEmptyGeometry
open private exterior_of_geometry from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureExclusion
open private liftMaskAction_flip transport_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureExclusion

private theorem ordered {S T : Finset Mask} {p : Mask}
    (hp : S ∩ T = {p}) (he : (S ∪ T)ᶜ.card = 2)
    (hSm : 6 ≤ S.card) (horder : S.card ≤ T.card)
    (hr : ExteriorCondition S) (hb : ExteriorCondition T)
    (hmR : RowSupported (S.map cubeMask.toEmbedding))
    (hmB : RowSupported (T.map cubeMask.toEmbedding))
    (hrec : Receivable (S ∪ T)ᶜ S T) : False := by
  let E := (S ∪ T)ᶜ
  let U := insert p E
  let R := S.erase p
  let B := T.erase p
  have hp₀ : p ∈ S ∩ T := by rw [hp]; exact mem_singleton_self p
  have hpS := (mem_inter.mp hp₀).1
  have hpT := (mem_inter.mp hp₀).2
  have hnot : p ∉ E := fun h => (mem_compl.mp h) (mem_union_left _ hpS)
  have hU : U.card = 3 := by
    rw [show U = insert p E from rfl, card_insert_of_notMem hnot, show E.card = 2 from he]
  have hRcard : R.card = S.card - 1 := card_erase_of_mem hpS
  have hcount := card_union_add_card_inter S T
  have hcomp := card_compl (S ∪ T)
  rw [Fintype.card_fin, he] at hcomp
  rw [hp, card_singleton] at hcount
  have hlo : 5 ≤ R.card := by omega
  have hhi : R.card ≤ 6 := by omega
  have hdisj : Disjoint R B := by
    refine disjoint_left.mpr fun q hqR hqB => ?_
    have hneq := (mem_erase.mp hqR).1
    apply hneq
    simpa only [hp, mem_singleton] using mem_inter.mpr ⟨(mem_erase.mp hqR).2,
      (mem_erase.mp hqB).2⟩
  have hUcomp : R ∪ B = univ \ U := by
    ext q
    by_cases hqp : q = p
    · subst q
      simp [R, B, U]
    · simp [R, B, U, E, hqp]
      tauto
  obtain ⟨k, F, π, hFU, hF⟩ := exists_representative hU
  let R' := R.map F.toEmbedding
  let B' := B.map F.toEmbedding
  have hFu : F p ∈ representative k := by
    rw [← hFU]
    exact mem_map.mpr ⟨p, mem_insert_self _ _, rfl⟩
  have hR' : R' ∪ B' = univ \ representative k := by
    change R.map F.toEmbedding ∪ B.map F.toEmbedding = _
    rw [← map_union, hUcomp, ← hFU]
    ext q
    simp [mem_map_equiv]
  have hsub : R' ⊆ univ \ representative k := hR' ▸ subset_union_left
  have hd' : Disjoint R' B' := (disjoint_map F.toEmbedding).mpr hdisj
  have hB' : B' = (univ \ representative k) \ R' := by
    rw [← hR', union_sdiff_distrib]
    simp [Finset.sdiff_eq_self_iff_disjoint.mpr hd'.symm]
  have hSF : S.map F.toEmbedding = insert (F p) R' := by
    change S.map F.toEmbedding = insert (F.toEmbedding p) (R.map F.toEmbedding)
    rw [← map_insert, show insert p R = S from insert_erase hpS]
  have hTF : T.map F.toEmbedding = insert (F p) B' := by
    change T.map F.toEmbedding = insert (F.toEmbedding p) (B.map F.toEmbedding)
    rw [← map_insert, show insert p B = T from insert_erase hpT]
  have hEF : E.map F.toEmbedding = (representative k).erase (F p) := by
    rw [← hFU, show U = insert p E from rfl, map_insert]
    ext q
    by_cases hqp : q = F p
    · subst q
      simp [mem_map_equiv, hnot]
    · simp [mem_map_equiv, hqp]
  have hrec' : Receivable ((representative k).erase (F p))
      (S.map F.toEmbedding) (T.map F.toEmbedding) := by
    intro q hq
    obtain ⟨u, rfl⟩ := F.surjective q
    rw [← hEF, mem_map_equiv, Equiv.symm_apply_apply] at hq
    simpa only [incoming_image F π hF, card_map] using hrec u hq
  have hRrow := (rowSupported_map_iff _ _ (liftMaskAction_flip F π hF) _).mpr hmR
  have hBrow := (rowSupported_map_iff _ _ (liftMaskAction_flip F π hF) _).mpr hmB
  rw [transport_support, hSF] at hRrow
  rw [transport_support, hTF, hB'] at hBrow
  have hr' := exterior_image F π hF hr
  have hb' := exterior_image F π hF hb
  rw [hSF] at hr'
  rw [hTF, hB'] at hb'
  rw [hSF, hTF, hB'] at hrec'
  exact not_receivable k hFu hsub (by simpa [R'] using hlo) (by simpa [R'] using hhi)
    hr' hb' hRrow hBrow hrec'

open Classical in
/-- In a separated union of at least 258 vertices of two balanced cubic
components, two empty chosen banks cannot coexist with exactly one mixed
chosen bank. -/
theorem no_two_empty {C D : Finset (Q 9)} (b : Bool)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hlargeC : 66 ≤ C.card) (hlargeD : 66 ≤ D.card) (hsize : 258 ≤ C.card + D.card)
    {R B : Finset Mask} (hC : chosenSupport C b = R.map cubeMask.toEmbedding)
    (hD : chosenSupport D b = B.map cubeMask.toEmbedding)
    (hM : (R ∩ B).card = 1) (hE : (R ∪ B)ᶜ.card = 2) : False := by
  obtain ⟨p, hp⟩ := card_eq_one.mp hM
  have hrec := has_receivers b hrC hrD hbC hbD hsep hsize hC hD
  have hloR := Q9FiveChosenSupportExclusion.six_le_chosenSupport_card b hrC hbC hlargeC
  have hloB := Q9FiveChosenSupportExclusion.six_le_chosenSupport_card b hrD hbD hlargeD
  rw [hC, card_map] at hloR
  rw [hD, card_map] at hloB
  have hr := exterior_of_geometry hrC hbC hC
  have hb := exterior_of_geometry hrD hbD hD
  have hmR := rowSupported_chosenSupport (b := b) hrC hbC
  have hmB := rowSupported_chosenSupport (b := b) hrD hbD
  rw [hC] at hmR
  rw [hD] at hmB
  rcases le_total R.card B.card with hle | hle
  · exact ordered hp hE hloR hle hr hb hmR hmB hrec
  · exact ordered ((inter_comm B R).trans hp) (union_comm R B ▸ hE)
      hloB hle hb hr hmB hmR (fun q hq => (hrec q (union_comm B R ▸ hq)).symm)

#print axioms no_two_empty

end Q9ThirteenTwoEmpty
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
