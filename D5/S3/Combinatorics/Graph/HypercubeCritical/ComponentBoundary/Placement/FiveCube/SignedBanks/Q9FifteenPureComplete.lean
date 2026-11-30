/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FifteenPureComplete
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Translate the exceptional bank to zero and choose the smaller colour support in arbitrary coordinates. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureComplete

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FifteenPureComplete

open Finset
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q IsBalanced)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9GeometricNumericalBridge (pureWords)
open Q9TransverseEdgeProfile (bank)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ChosenBankTransport (transverse chosenSupport)
open Q9ChosenSquareOrbitCapacity (NoChosenContact)
open Q9TransverseActionGeometry (transport noChosenContact_comm)
open Q9TightDistanceTwoNormalized (normalize_differingAxes)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize origin)
open Q9SixteenPureComplete (noChosenContact_of_missing_displacements)
open private exists_axis_permutation normalize_bank normalize_missing_displacements
  normalize_regular_balanced from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureComplete
open private differingAxes from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private translateMask translateMask_zero translateMask_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits
open private liftMaskAction liftMaskAction_flip transport_support from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureExclusion

open Classical in
/-- Among two supports complementary off zero and agreeing at zero, the smaller
support has at most seven nonzero masks. -/
private theorem small_support {P T : Finset Mask}
    (hzero : (0 : Mask) ∈ P ↔ (0 : Mask) ∈ T)
    (hrest : ∀ p : Mask, p ≠ 0 → (p ∈ P ↔ p ∉ T))
    (hle : P.card ≤ T.card) :
    P.card ≤ (if (0 : Mask) ∈ P then 8 else 7) := by
  have hdisj : Disjoint (P.erase 0) (T.erase 0) := by
    apply disjoint_left.mpr
    intro p hp ht
    exact (hrest p (mem_erase.mp hp).1).mp (mem_erase.mp hp).2 (mem_erase.mp ht).2
  have hunion : P.erase 0 ∪ T.erase 0 = (univ : Finset Mask).erase 0 := by
    ext p
    simp only [mem_union, mem_erase, mem_univ, and_true]
    by_cases hp : p = 0
    · simp [hp]
    · simp [hp, hrest p hp]
      exact Or.symm (Classical.em _)
  have hcard : (P.erase 0).card + (T.erase 0).card = 15 := by
    rw [← card_union_of_disjoint hdisj, hunion, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  by_cases hp : (0 : Mask) ∈ P
  · have ht := hzero.mp hp
    rw [card_erase_of_mem hp, card_erase_of_mem ht] at hcard
    simp only [hp, ite_true]
    omega
  · have ht : (0 : Mask) ∉ T := fun ht => hp (hzero.mpr ht)
    rw [erase_eq_of_notMem hp, erase_eq_of_notMem ht] at hcard
    simp only [hp, ite_false]
    omega

set_option maxHeartbeats 1000000 in
open Classical in
/-- Fifteen pure chosen-parity words are impossible when one free axis has no
distance-two displacement with any transverse axis. -/
theorem no_fifteen_pure {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j : Fin 9} (hj : j ∈ univ.map e)
    (hmissing : ∀ i ∉ univ.map e, ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hlargeC : 66 ≤ C.card) (hlargeD : 66 ≤ D.card)
    (hsize : C.card + D.card = 258) (hP : (pureWords C D b g).card = 15) : False := by
  obtain ⟨σ, hσ0, hσg⟩ := exists_axis_permutation e g hcover hj
  let E := normalize σ origin
  let R := C.map E.toEmbedding
  let B := D.map E.toEmbedding
  obtain ⟨hrR, hbR⟩ := normalize_regular_balanced σ hrC hc
  obtain ⟨hrB, hbB⟩ := normalize_regular_balanced σ hrD hd
  have hcontact : NoChosenContact R B b :=
    noChosenContact_of_missing_displacements (normalize_missing_displacements b g σ hσ0 hσg
      (fun i => hmissing (g i) ((hcover (g i)).mpr ⟨i, rfl⟩)))
  have hsep' : ∀ x ∈ R, ∀ y ∈ B, ¬ (hypercube 9).Adj x y := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    change (differingAxes (normalize σ origin u) (normalize σ origin v)).card = 1 at hxy
    rw [normalize_differingAxes, card_map] at hxy
    change hammingDist u v = 1 at hxy
    exact (by omega : ¬ 2 ≤ hammingDist u v) (hsep u hu v hv)
  have hsingle : (univ \ pureWords C D b g).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), hP, card_univ]
    simp [Q]
  obtain ⟨q, hq⟩ := card_eq_one.mp hsingle
  let z := cubeMask.symm q
  let P := (chosenSupport R b).map cubeMask.symm.toEmbedding
  let T := (chosenSupport B b).map cubeMask.symm.toEmbedding
  have hR : chosenSupport R b = P.map cubeMask.toEmbedding := by
    ext p
    simp [P]
  have hB : chosenSupport B b = T.map cubeMask.toEmbedding := by
    ext p
    simp [T]
  have hsupport (A : Finset (Q 9)) (p : Q 4) :
      p ∈ chosenSupport (A.map E.toEmbedding) b ↔ (bank A g b p).Nonempty := by
    simp only [chosenSupport, mem_filter, mem_univ, true_and]
    rw [normalize_bank σ g hσg, map_nonempty]
  have hpure (p : Mask) : cubeMask p ∈ pureWords C D b g ↔ (p ∈ P ↔ p ∉ T) := by
    have hleft : p ∈ P ↔ (bank C g b (cubeMask p)).Nonempty := by
      simpa only [P, mem_map_equiv, Equiv.symm_symm] using hsupport C (cubeMask p)
    have hright : p ∈ T ↔ (bank D g b (cubeMask p)).Nonempty := by
      simpa only [T, mem_map_equiv, Equiv.symm_symm] using hsupport D (cubeMask p)
    rw [hleft, hright]
    by_cases hC : bank C g b (cubeMask p) = ∅ <;>
      by_cases hD : bank D g b (cubeMask p) = ∅ <;>
      simp [pureWords, hC, hD, Finset.nonempty_iff_ne_empty]
  have hnonpure (p : Mask) : cubeMask p ∈ pureWords C D b g ↔ p ≠ z := by
    have hn : cubeMask p ∉ pureWords C D b g ↔ cubeMask p = q := by
      calc
        cubeMask p ∉ pureWords C D b g ↔ cubeMask p ∈ univ \ pureWords C D b g := by simp
        _ ↔ cubeMask p = q := by rw [hq, mem_singleton]
    have he : cubeMask p = q ↔ p = z := by
      rw [← cubeMask.apply_symm_apply q, cubeMask.injective.eq_iff]
    rw [he] at hn
    simpa only [not_not] using not_congr hn
  let A := translateMask z
  let U := P.map A.toEmbedding
  let V := T.map A.toEmbedding
  have htranslated (p : Mask) : (p ∈ U ↔ p ∉ V) ↔ p ≠ 0 := by
    obtain ⟨r, rfl⟩ := A.surjective p
    simp only [U, V, mem_map_equiv, Equiv.symm_apply_apply]
    rw [← hpure, hnonpure, ← translateMask_zero z]
    exact not_congr A.injective.eq_iff.symm
  have hzero : (0 : Mask) ∈ U ↔ (0 : Mask) ∈ V := by
    have hz := htranslated 0
    tauto
  have hrest (p : Mask) (hp : p ≠ 0) : p ∈ U ↔ p ∉ V :=
    (htranslated p).mpr hp
  have hrest' (p : Mask) (hp : p ≠ 0) : p ∈ V ↔ p ∉ U := by
    constructor
    · intro hv hu
      exact (hrest p hp).mp hu hv
    · intro hnu
      by_contra hnv
      exact hnu ((hrest p hp).mpr hnv)
  obtain ⟨hR', hB', hcardR, hcardB, _, _, ⟨hrR', hbR'⟩, ⟨hrB', hbB'⟩,
      hsep'', hcontact'⟩ :=
    transport (liftMaskAction_flip A (Equiv.refl (Fin 4)) (translateMask_flip z))
      b hrR hrB hbR hbB hsep' hcontact
  rw [hR, transport_support] at hR'
  rw [hB, transport_support] at hB'
  have hlargeR : 66 ≤ R.card := by simpa only [R, card_map] using hlargeC
  have hlargeB : 66 ≤ B.card := by simpa only [B, card_map] using hlargeD
  have hsizeRB : R.card + B.card = 258 := by simpa only [R, B, card_map] using hsize
  by_cases hle : U.card ≤ V.card
  · exact Q9FifteenPureExclusion.no_fifteen_pure (P := U) (T := V)
      hrR' hbR' hrB' hbB' hR' hB' hzero hrest (small_support hzero hrest hle)
      (by rw [hcardR]; exact hlargeR) hsep'' hcontact'
      (by rw [hcardR, hcardB]; exact hsizeRB)
  · exact Q9FifteenPureExclusion.no_fifteen_pure (P := V) (T := U)
      hrB' hbB' hrR' hbR' hB' hR' hzero.symm hrest'
      (small_support hzero.symm hrest' (Nat.le_of_lt (Nat.lt_of_not_ge hle)))
      (by rw [hcardB]; exact hlargeB) (fun x hx y hy ha => hsep'' y hy x hx ha.symm)
      (noChosenContact_comm.mp hcontact') (by rw [hcardB, hcardR, Nat.add_comm]; exact hsizeRB)

#print axioms no_fifteen_pure

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FifteenPureComplete
