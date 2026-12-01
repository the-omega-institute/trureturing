/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9ExposedSingletonOrbits
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A singleton pure colour fixes the translation in the four-cube orbit reduction. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SevenPureProfileTransport
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9GeometricNumericalBridge
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9PureInvariantCut
import Mathlib.Combinatorics.Colex

/-! Coordinate permutations classify fully exposed layouts after translating the
singleton to zero. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9GeometricNumericalBridge

open Q9MonochromaticProfiles (Mask maskFlip)
open Q9SevenPureNumericalProfile (Counts)

theorem ProbeBounds.reindex {K : Counts} (h : ProbeBounds K)
    (E : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4))
    (hE : ∀ p i, E (maskFlip p i) = maskFlip (E p) (σ i)) :
    ProbeBounds (K.reindex E σ) := by
  have flip_symm (p : Mask) (i : Fin 4) :
      E.symm (maskFlip p i) = maskFlip (E.symm p) (σ.symm i) := by
    apply E.injective
    rw [E.apply_symm_apply, hE, E.apply_symm_apply, σ.apply_symm_apply]
  exact {
    variable_caps := fun c p => h.variable_caps c (E.symm p)
    direction_upper := h.direction_upper
    edge_upper := fun c p i => h.edge_upper c (E.symm p) (σ.symm i)
    edge_other_source := fun c p i => h.edge_other_source c (E.symm p) (σ.symm i)
    edge_other_target := fun c p i => by
      simpa only [Counts.reindex, flip_symm] using
        h.edge_other_target c (E.symm p) (σ.symm i) }

theorem ProbeBounds.swapColours {K : Counts} (h : ProbeBounds K) :
    ProbeBounds K.swapColours where
  variable_caps c := h.variable_caps (!c)
  direction_upper c := h.direction_upper (!c)
  edge_upper c := h.edge_upper (!c)
  edge_other_source c := h.edge_other_source (!c)
  edge_other_target c := h.edge_other_target (!c)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9GeometricNumericalBridge

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedSingletonOrbits

open Finset
open Q9MonochromaticProfiles (Mask cubeMask maskFlip normalizeAt star)
open Q9SevenPureNumericalProfile (mixed exposed)
open private relabel relabel_flip relabel_zero star_eq encode_flip decode_flip decode from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private translate translate_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.Translation.HuangTranslationObstruction

/-- Six-point majority representatives with the singleton fixed at zero. -/
def representatives : Finset (Finset Mask) :=
  {{3, 5, 6, 7, 9, 10}, {3, 5, 6, 7, 9, 11}, {3, 5, 6, 7, 9, 14},
   {3, 5, 6, 7, 11, 13}, {3, 5, 6, 9, 10, 12}, {3, 5, 6, 9, 10, 13},
   {3, 5, 6, 9, 10, 15}, {3, 5, 6, 9, 11, 13}, {3, 5, 6, 9, 11, 14},
   {3, 5, 6, 9, 11, 15}, {3, 5, 6, 9, 14, 15}, {3, 5, 6, 11, 13, 14},
   {3, 5, 6, 11, 13, 15}, {3, 5, 7, 9, 11, 13}, {3, 5, 7, 9, 11, 14},
   {3, 5, 7, 9, 11, 15}, {3, 5, 7, 9, 14, 15}, {3, 5, 7, 10, 11, 12},
   {3, 5, 7, 10, 11, 13}, {3, 5, 7, 10, 11, 15}, {3, 5, 7, 10, 12, 14},
   {3, 5, 7, 10, 12, 15}, {3, 5, 7, 10, 13, 14}, {3, 5, 7, 10, 13, 15},
   {3, 5, 7, 10, 14, 15}, {3, 5, 7, 11, 13, 14}, {3, 5, 7, 11, 13, 15},
   {3, 5, 7, 11, 14, 15}, {3, 5, 10, 13, 14, 15}, {3, 5, 11, 13, 14, 15},
   {3, 7, 11, 12, 13, 14}, {3, 7, 11, 12, 13, 15}}

def layout (A : Finset Mask) : Bool → Finset Mask
  | false => {0}
  | true => A

private def key (A : Finset Mask) : ℕ :=
  ∑ p ∈ A.image Fin.val, 2 ^ p

private theorem key_injective : Function.Injective key := by
  intro A B h
  apply Finset.image_injective Fin.val_injective
  simpa only [key, Finset.toFinset_bitIndices_sum_two_pow] using
    congrArg (fun k : ℕ => k.bitIndices.toFinset) h

private def representativeKeys : List ℕ :=
  [1768, 2792, 17128, 10472, 5736, 9832, 34408, 10856,
   19048, 35432, 49768, 26728, 43112, 10920, 19112, 35496,
   49832, 7336, 11432, 36008, 21672, 38056, 25768, 42152,
   50344, 26792, 43176, 51368, 58408, 59432, 30856, 47240]

private theorem representativeKeys_eq : representativeKeys.toFinset = representatives.image key := by
  decide +kernel

-- Each table stores the images of the sixteen masks in four-bit digits.
private def permutationTables : List ℕ :=
  [18364758544493064720, 18364683486789906960, 18355225778678027280,
   18355113192123290640, 18336085189344794640, 18336047660493215760,
   18297203519274627360, 18297128461571469600, 18282904370552071200,
   18282773019571545120, 18263763781218838560, 18263707487941470240,
   18152560703022715200, 18152448116467978560, 18147794320115196480,
   18147662969134670400, 18119083436115347520, 18119064671689558080,
   17863200012815733120, 17863162483964154240, 17858433629908214400,
   17858377336630846080, 17848863335241598080, 17848844570815808640]

private def imageVal (table : ℕ) (p : Mask) : ℕ :=
  (table >>> (4 * p.val)) &&& 15

private def tableAgrees (table : ℕ) (σ : Equiv.Perm (Fin 4)) : Bool :=
  (List.finRange 16).all fun p => imageVal table p == (relabel σ p).val

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
-- Check the action on all sixteen vertices for each of the twenty-four tables.
private theorem tables_sound :
    permutationTables.all (fun t => (permsOfList (List.finRange 4)).any (tableAgrees t)) =
      true := by
  decide_cbv

private def outside : List Mask := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]

private theorem outside_eq : ((univ : Finset Mask) \ star).val = (outside : Multiset Mask) := by
  decide +kernel

private def candidates := outside.sublistsLen 6

-- One permutation index per candidate, in the order of List.sublistsLen.
-- The entries for the thirty layouts with a pure interior are unused.
private def witnessIndices : List ℕ :=
  [21, 11, 17, 9, 15, 9, 9, 0, 23, 0, 21, 21, 21, 17, 0, 11, 11, 11, 9, 21, 11, 17,
   15, 9, 9, 9, 15, 9, 22, 0, 19, 0, 21, 21, 17, 9, 22, 17, 17, 19, 0, 23, 23, 15,
   15, 15, 21, 21, 21, 20, 0, 20, 20, 20, 18, 0, 20, 20, 18, 18, 18, 18, 18, 18, 14, 22,
   17, 22, 12, 3, 3, 17, 22, 17, 19, 15, 19, 21, 21, 23, 15, 19, 15, 21, 16, 16, 15, 23,
   16, 23, 0, 5, 11, 0, 11, 5, 17, 0, 17, 9, 5, 9, 11, 11, 11, 10, 0, 10, 10, 10,
   8, 23, 16, 16, 13, 2, 2, 16, 23, 16, 4, 10, 0, 10, 4, 4, 4, 4, 4, 4, 5, 5,
   5, 11, 17, 11, 9, 9, 5, 11, 16, 8, 20, 10, 16, 18, 0, 22, 22, 18, 14, 18, 20, 20,
   22, 4, 16, 0, 16, 4, 4, 4, 10, 16, 10, 18, 4, 4, 16, 22, 16, 9, 15, 5, 17, 8,
   14, 8, 8, 14, 8, 8, 8, 14, 8, 14, 14, 14, 20, 20, 20, 14, 18, 14, 20, 8, 4, 8,
   10, 10, 10, 8, 8, 4, 10, 8, 14, 4, 16, 8, 17, 21, 13, 13, 13, 21, 11, 3, 3, 3,
   11, 9, 15, 9, 9, 0, 0, 9, 0, 15, 9, 16, 0, 6, 0, 0, 7, 21, 13, 21, 7, 7,
   7, 13, 13, 13, 1, 3, 11, 11, 1, 1, 1, 3, 3, 3, 7, 1, 1, 9, 15, 9, 0, 7,
   1, 9, 20, 6, 20, 12, 20, 18, 0, 18, 18, 13, 7, 13, 19, 19, 19, 1, 20, 11, 17, 1,
   1, 1, 1, 1, 3, 13, 7, 13, 13, 19, 15, 0, 13, 7, 13, 12, 12, 12, 20, 6, 6, 6,
   12, 12, 12, 12, 6, 12, 18, 18, 18, 6, 6, 6, 18, 6, 6, 6, 6, 12, 6, 1, 6, 1,
   1, 7, 7, 7, 13, 7, 10, 0, 2, 10, 10, 0, 21, 10, 16, 7, 7, 7, 7, 13, 7, 4,
   4, 0, 4, 1, 3, 3, 5, 5, 5, 1, 3, 3, 3, 9, 5, 0, 1, 3, 3, 2, 2, 2,
   10, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 2, 0, 7, 0, 0, 0, 2, 2, 4, 4,
   4, 0, 0, 0, 4, 1, 1, 1, 3, 1, 8, 14, 8, 8, 6, 0, 0, 8, 14, 8, 12, 6,
   12, 12, 18, 14, 6, 6, 6, 12, 0, 2, 2, 2, 8, 4, 0, 0, 0, 2, 0, 6, 0, 0,
   1, 0, 0, 8, 0, 14, 8, 0, 6, 0, 8, 0, 12, 6, 12, 6, 0, 0, 2, 2, 0, 0]

private def isExposedRow (row : List Mask) : Bool :=
  let pure := 0 :: row
  pure.all fun p => (List.finRange 4).any fun i => !(pure.contains (maskFlip p i))

private def checkedKey (table : ℕ) (row : List Mask) : ℕ :=
  (row.map fun p => 1 <<< imageVal table p).sum

private def verifyRow (r : List Mask × ℕ) : Bool :=
  !(isExposedRow r.1) ||
    match permutationTables[r.2]? with
    | none => false
    | some t => representativeKeys.contains (checkedKey t r.1)

private def witnessedCandidates := candidates.zip witnessIndices

private theorem joinVerified (i n : ℕ)
    (first : ((witnessedCandidates.drop i).take n).all verifyRow = true)
    (rest : (witnessedCandidates.drop (i + n)).all verifyRow = true) :
    (witnessedCandidates.drop i).all verifyRow = true := by
  rw [← List.drop_take_append_drop witnessedCandidates i n, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨first, rest⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock0 :
    ((witnessedCandidates.drop 0).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock32 :
    ((witnessedCandidates.drop 32).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock64 :
    ((witnessedCandidates.drop 64).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock96 :
    ((witnessedCandidates.drop 96).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock128 :
    ((witnessedCandidates.drop 128).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock160 :
    ((witnessedCandidates.drop 160).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock192 :
    ((witnessedCandidates.drop 192).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock224 :
    ((witnessedCandidates.drop 224).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock256 :
    ((witnessedCandidates.drop 256).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock288 :
    ((witnessedCandidates.drop 288).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock320 :
    ((witnessedCandidates.drop 320).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock352 :
    ((witnessedCandidates.drop 352).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock384 :
    ((witnessedCandidates.drop 384).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock416 :
    ((witnessedCandidates.drop 416).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
-- Check one block of the 462 possible layouts.
private theorem verifyBlock448 :
    ((witnessedCandidates.drop 448).take 32).all verifyRow = true := by
  decide_cbv

set_option maxRecDepth 4000 in
private theorem verifyCover : witnessedCandidates.all verifyRow = true := by
  have hlength : witnessedCandidates.length ≤ 480 := by
    rw [witnessedCandidates, List.length_zip]
    exact (min_le_right _ _).trans (by decide : witnessIndices.length ≤ 480)
  have last : (witnessedCandidates.drop 480).all verifyRow = true := by
    rw [List.drop_eq_nil_of_le hlength]
    rfl
  have h448 := joinVerified 448 32 verifyBlock448 last
  have h416 := joinVerified 416 32 verifyBlock416 h448
  have h384 := joinVerified 384 32 verifyBlock384 h416
  have h352 := joinVerified 352 32 verifyBlock352 h384
  have h320 := joinVerified 320 32 verifyBlock320 h352
  have h288 := joinVerified 288 32 verifyBlock288 h320
  have h256 := joinVerified 256 32 verifyBlock256 h288
  have h224 := joinVerified 224 32 verifyBlock224 h256
  have h192 := joinVerified 192 32 verifyBlock192 h224
  have h160 := joinVerified 160 32 verifyBlock160 h192
  have h128 := joinVerified 128 32 verifyBlock128 h160
  have h96 := joinVerified 96 32 verifyBlock96 h128
  have h64 := joinVerified 64 32 verifyBlock64 h96
  have h32 := joinVerified 32 32 verifyBlock32 h64
  have h0 := joinVerified 0 32 verifyBlock0 h32
  exact h0

private theorem cover (A : Finset Mask)
    (hA : A ∈ ((univ : Finset Mask) \ star).powersetCard 6)
    (hx : ∀ c, ∀ p ∈ layout A c, exposed (layout A) p) :
    ∃ σ : Equiv.Perm (Fin 4), A.map (relabel σ).toEmbedding ∈ representatives := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hA
  have hval : A.val ∈ Multiset.powersetCard 6 ((univ : Finset Mask) \ star).val :=
    Multiset.mem_powersetCard.mpr ⟨val_le_iff.mpr hsub, hcard⟩
  rw [outside_eq, Multiset.powersetCard_coe, Multiset.mem_coe] at hval
  obtain ⟨row, hr, he⟩ := List.mem_map.mp hval
  have hrow : row.toFinset = A := by
    ext p
    change p ∈ row.toFinset ↔ p ∈ A.val
    rw [← he]
    simp
  have hnodup : row.Nodup :=
    (List.mem_sublistsLen.mp hr).1.nodup (by decide : outside.Nodup)
  have helem : isExposedRow row = true := by
    refine List.all_eq_true.mpr fun p hp => ?_
    have hm : p = 0 ∨ p ∈ A := by simpa [← hrow] using hp
    have hex : exposed (layout A) p := by
      rcases hm with rfl | hm
      · exact hx false 0 (by simp [layout])
      · exact hx true p hm
    obtain ⟨i, hi⟩ := hex
    refine List.any_eq_true.mpr ⟨i, by simp, ?_⟩
    simpa [mixed, layout, ← hrow] using hi
  have hproj : witnessedCandidates.map Prod.fst = candidates :=
    List.map_fst_zip (by
      change (outside.sublistsLen 6).length ≤ witnessIndices.length
      rw [List.length_sublistsLen]
      decide +kernel)
  have hcand : row ∈ witnessedCandidates.map Prod.fst := hproj ▸ hr
  obtain ⟨⟨other, i⟩, hi, hother⟩ := List.mem_map.mp hcand
  dsimp at hother
  subst other
  have hv := (List.all_eq_true.mp verifyCover) (row, i) hi
  simp only [verifyRow, helem, Bool.not_true, Bool.false_or] at hv
  cases ht : permutationTables[i]? with
  | none => simp [ht] at hv
  | some t =>
    have hm : t ∈ permutationTables := List.mem_of_getElem? ht
    obtain ⟨σ, _, hσ⟩ := List.any_eq_true.mp ((List.all_eq_true.mp tables_sound) t hm)
    have htσ (p : Mask) : imageVal t p = (relabel σ p).val :=
      beq_iff_eq.mp ((List.all_eq_true.mp hσ) p (by simp))
    have hk : key (A.map (relabel σ).toEmbedding) = checkedKey t row := by
      rw [← hrow, key, sum_image (fun _ _ _ _ h => Fin.val_injective h), sum_map]
      rw [List.sum_toFinset _ hnodup]
      simp only [checkedKey, Nat.shiftLeft_eq, Nat.one_mul, htσ]
      rfl
    have hrep : checkedKey t row ∈ representativeKeys.toFinset := by
      simpa [ht] using hv
    rw [representativeKeys_eq, ← hk] at hrep
    obtain ⟨R, hR, he⟩ := mem_image.mp hrep
    exact ⟨σ, key_injective he ▸ hR⟩

private def chart (z : Mask) (σ : Equiv.Perm (Fin 4)) : Mask ≃ Mask :=
  cubeMask.trans (normalizeAt (cubeMask z) σ)

private theorem chart_zero (z : Mask) (σ : Equiv.Perm (Fin 4)) : chart z σ z = 0 := by
  change relabel σ (cubeMask.symm (translate (cubeMask z) (cubeMask z))) = 0
  have h : translate (cubeMask z) (cubeMask z) = cubeMask 0 := by
    funext i
    simp [translate, cubeMask, decode]
  rw [h, cubeMask.symm_apply_apply, relabel_zero]

private theorem chart_flip (z : Mask) (σ : Equiv.Perm (Fin 4)) (p : Mask) (i : Fin 4) :
    chart z σ (maskFlip p i) = maskFlip (chart z σ p) (σ i) := by
  change relabel σ (cubeMask.symm
    (translate (cubeMask z) (cubeMask (maskFlip p i)))) = _
  rw [decode_flip, translate_flip, encode_flip, relabel_flip]
  rfl

/-- Translation and a coordinate permutation send any fully exposed
singleton layout to a listed representative. -/
theorem covered (z : Mask) (A : Finset Mask) (hA : A.card = 6) (hz : z ∉ A)
    (hsep : ∀ i : Fin 4, maskFlip z i ∉ A)
    (hex : ∀ p ∈ insert z A, ∃ i : Fin 4, maskFlip p i ∉ insert z A) :
    ∃ (E : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4)),
      E z = 0 ∧ A.map E.toEmbedding ∈ representatives ∧
      ∀ p i, E (maskFlip p i) = maskFlip (E p) (σ i) := by
  let E := chart z (Equiv.refl (Fin 4))
  let B := A.map E.toEmbedding
  have hE0 : E z = 0 := chart_zero _ _
  have hflip (p : Mask) (i : Fin 4) : E (maskFlip p i) = maskFlip (E p) i :=
    chart_flip z (Equiv.refl (Fin 4)) p i
  have hb : B ∈ ((univ : Finset Mask) \ star).powersetCard 6 := by
    refine mem_powersetCard.mpr ⟨?_, (card_map _).trans hA⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    rw [star_eq, mem_insert, mem_image]
    rintro (h | ⟨i, _, h⟩)
    · exact hz (E.injective (h.trans hE0.symm) ▸ hp)
    · have he := hflip z i
      rw [hE0] at he
      exact hsep i ((E.injective (he.trans h)).symm ▸ hp)
  have hexB : ∀ c, ∀ p ∈ layout B c, exposed (layout B) p := by
    intro c p hp
    obtain ⟨q, rfl⟩ := E.surjective p
    have hq : q ∈ insert z A := by
      cases c
      · have hp0 : E q = 0 := mem_singleton.mp hp
        exact mem_insert.mpr (Or.inl (E.injective (hp0.trans hE0.symm)))
      · have hq := mem_map_equiv.mp (show E q ∈ B from hp)
        exact mem_insert_of_mem (by simpa only [E.symm_apply_apply] using hq)
    obtain ⟨i, hi⟩ := hex q hq
    refine ⟨i, ?_⟩
    rw [← hflip]
    have hnz : E (maskFlip q i) ≠ 0 := fun h =>
      hi (mem_insert.mpr (Or.inl (E.injective (h.trans hE0.symm))))
    have hnA : maskFlip q i ∉ A := fun h => hi (mem_insert_of_mem h)
    simp [mixed, layout, B, hnz, hnA]
  obtain ⟨σ, hσ⟩ := cover B hb hexB
  refine ⟨E.trans (relabel σ), σ, ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, hE0, relabel_zero]
  · change A.map (E.toEmbedding.trans (relabel σ).toEmbedding) ∈ _
    rwa [← map_map]
  · intro p i
    change relabel σ (E (maskFlip p i)) = maskFlip (relabel σ (E p)) (σ i)
    rw [hflip, relabel_flip]

open Q9SevenPureNumericalProfile (Counts Admissible)
open Q9GeometricNumericalBridge (SevenPureLayout ProbeBounds)

private theorem with_singleton_first {K : Counts} {L : Bool → Finset Mask}
    (h : Admissible K L) (hb : ProbeBounds K) (hL : SevenPureLayout L)
    (hc : (L false).card = 1) :
    ∃ A ∈ representatives, ∃ T : Counts, Admissible T (layout A) ∧ ProbeBounds T := by
  obtain ⟨z, hz⟩ := card_eq_one.mp hc
  have hnot : z ∉ L true := fun hp =>
    disjoint_left.mp hL.disjoint (by simp [hz]) hp
  have hsize : (L true).card = 6 := by have := hL.pure_card; omega
  have hsep (i : Fin 4) : maskFlip z i ∉ L true :=
    hL.no_opposite_edge false z (by simp [hz]) i
  have hex (p : Mask) (hp : p ∈ insert z (L true)) :
      ∃ i : Fin 4, maskFlip p i ∉ insert z (L true) := by
    have hstep (q : Mask) : q ∈ mixed L ↔ q ∉ insert z (L true) := by
      simp [mixed, hz, mem_insert]
    rcases mem_insert.mp hp with rfl | hp
    · obtain ⟨i, hi⟩ := hL.fully_exposed false p (by simp [hz])
      exact ⟨i, (hstep _).mp hi⟩
    · obtain ⟨i, hi⟩ := hL.fully_exposed true p hp
      exact ⟨i, (hstep _).mp hi⟩
  obtain ⟨E, σ, hz0, hA, hE⟩ := covered z (L true) hsize hnot hsep hex
  refine ⟨_, hA, K.reindex E σ, ?_, hb.reindex E σ hE⟩
  have hL' : (fun c => (L c).map E.toEmbedding) = layout ((L true).map E.toEmbedding) := by
    funext c
    cases c
    · simp [layout, hz, hz0]
    · rfl
  rw [← hL']
  exact h.reindex E σ hE

/-- Every admissible count profile from the fully exposed branch can be
transported to a representative with the minority colour at zero. -/
theorem admissible_normal_form {K : Counts} {L : Bool → Finset Mask}
    (h : Admissible K L) (hb : ProbeBounds K) (hL : SevenPureLayout L) :
    ∃ A ∈ representatives, ∃ T : Counts, Admissible T (layout A) ∧ ProbeBounds T := by
  rcases hL.singleton_colour with h₀ | h₁
  · exact with_singleton_first h hb hL h₀
  · let L' (c : Bool) := L (!c)
    have hM : mixed L' = mixed L := by simp [mixed, L', union_comm]
    refine with_singleton_first h.swapColours hb.swapColours ?_ h₁
    refine ⟨hL.disjoint.symm, ?_, ?_, fun c => hL.bichromatic (!c),
      fun c p hp i => hL.no_opposite_edge (!c) p hp i, ?_, Or.inl h₁⟩
    · simpa [L', Nat.add_comm] using hL.pure_card
    · rw [hM]
      exact hL.mixed_card
    · intro c p hp
      obtain ⟨i, hi⟩ := hL.fully_exposed (!c) p hp
      exact ⟨i, hM.symm ▸ hi⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedSingletonOrbits
