/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9SixteenPureComplete
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [arXiv:2610.09483v1]
   utility: none
   digest: A coordinate normalization carries the signed transverse obstruction to any complementary axes containing an inactive free axis. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9GeometricNumericalData
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoNormalized

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureComplete

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip IsBalanced)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9GeometricNumericalBridge (pureWords)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9MonochromaticProfiles (cubeMask)
open Q9ChosenBankTransport (lift transverse chosenSupport maskWord)
open Q9ChosenSquareOrbitCapacity (NoChosenContact chosenAt maskFlip maskWord_flip)
open Q9TightDistanceTwoNormalized
  (normalize_differingAxes normalize_minimumDisplacements parity_normalize)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize origin)
open private normalize_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
open private differingAxes mem_minimumDisplacements from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private diff_pair from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightContactStar
open private flip_lift_free flip_lift_transverse from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3

open Classical in
/-- Missing first-free/transverse displacements rule out the corresponding
opposite-colour contacts in the chosen parity. -/
theorem noChosenContact_of_missing_displacements {R B : Finset (Q 9)} {b : Bool}
    (hmissing : ∀ i : Fin 4,
      ({transverse i, 0} : Finset (Fin 9)) ∉ minimumDisplacements R B b 2) :
    NoChosenContact R B b := by
  intro u p i hp hq
  simp only [chosenAt, mem_filter, mem_univ, true_and] at hp hq
  let x := lift u (maskWord p)
  have he : flip (flip x 0) (transverse i) =
      lift (flip u 0) (maskWord (maskFlip p i)) := by
    change flip (flip x ((0 : Fin 5).castAdd 4)) (transverse i) = _
    rw [show x = lift u (maskWord p) from rfl, flip_lift_free, flip_lift_transverse,
      maskWord_flip]
  have hne : (0 : Fin 9) ≠ transverse i := by
    intro hi
    have hv : 0 = 5 + i.val := congrArg Fin.val hi
    omega
  have hd : differingAxes x (flip (flip x 0) (transverse i)) = {0, transverse i} :=
    diff_pair x hne
  have hdist : hammingDist x (flip (flip x 0) (transverse i)) = 2 := by
    change (differingAxes x (flip (flip x 0) (transverse i))).card = 2
    rw [hd, card_pair hne]
  exact hmissing i (mem_minimumDisplacements.mpr
    ⟨x, hp.1, _, he ▸ hq.1, hp.2, hdist, hd.trans (pair_comm _ _)⟩)

open Classical in
private theorem exists_axis_permutation (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j) {j : Fin 9} (hj : j ∈ univ.map e) :
    ∃ σ : Equiv.Perm (Fin 9), σ 0 = j ∧ ∀ i, σ (transverse i) = g i := by
  obtain ⟨k, _, hk⟩ := mem_map.mp hj
  have hdisjoint (a : Fin 5) (i : Fin 4) : e a ≠ g i := by
    intro heq
    exact (hcover (g i)).mpr ⟨i, rfl⟩ (mem_map.mpr ⟨a, mem_univ _, heq⟩)
  let f : Fin 5 ⊕ Fin 4 → Fin 9 := Sum.elim (fun a => e (Equiv.swap 0 k a)) g
  have hinj : Function.Injective f := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl ((Equiv.swap 0 k).injective (e.injective hab))
    · exact (hdisjoint _ _ hab).elim
    · exact (hdisjoint _ _ hab.symm).elim
    · exact congrArg Sum.inr (g.injective hab)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
  let σ : Equiv.Perm (Fin 9) := finSumFinEquiv.symm.trans (Equiv.ofBijective f hbij)
  refine ⟨σ, ?_, ?_⟩
  · change f (finSumFinEquiv.symm ((0 : Fin 5).castAdd 4)) = j
    rw [finSumFinEquiv_symm_apply_castAdd]
    change e (Equiv.swap 0 k 0) = j
    rw [Equiv.swap_apply_left, hk]
  · intro i
    change f (finSumFinEquiv.symm (Fin.natAdd 5 i)) = g i
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl

private theorem parity_origin : parity origin = false := by
  change (∑ _ : Fin 9, (0 : Bool)) = 0
  simp

private theorem normalize_origin_parity (σ : Equiv.Perm (Fin 9)) (x : Q 9) :
    parity (normalize σ origin x) = parity x := by
  rw [parity_normalize, parity_origin]
  cases parity x <;> rfl

private theorem normalize_origin_apply (σ : Equiv.Perm (Fin 9)) (x : Q 9) (i : Fin 9) :
    normalize σ origin x i = x (σ i) := by
  change (x (σ i) != false) = x (σ i)
  cases x (σ i) <;> rfl

private theorem normalize_bank (σ : Equiv.Perm (Fin 9)) (g : Fin 4 ↪ Fin 9)
    (hσ : ∀ i, σ (transverse i) = g i) (C : Finset (Q 9)) (b : Bool) (p : Q 4) :
    bank (C.map (normalize σ origin).toEmbedding) transverse b p =
      (bank C g b p).map (normalize σ origin).toEmbedding := by
  ext y
  obtain ⟨x, rfl⟩ := (normalize σ origin).surjective y
  have hproj : normalize σ origin x ∘ transverse = x ∘ g := by
    funext i
    simp only [Function.comp_apply, normalize_origin_apply, hσ]
  simp only [mem_bank, mem_map_equiv, Equiv.symm_apply_apply, normalize_origin_parity, hproj]

open Classical in
private theorem normalize_missing_displacements {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (σ : Equiv.Perm (Fin 9)) {j : Fin 9}
    (hσ0 : σ 0 = j) (hσg : ∀ i, σ (transverse i) = g i)
    (hmissing : ∀ i : Fin 4, ({g i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2) :
    ∀ i : Fin 4, ({transverse i, 0} : Finset (Fin 9)) ∉
      minimumDisplacements (C.map (normalize σ origin).toEmbedding)
        (D.map (normalize σ origin).toEmbedding) b 2 := by
  have hshift : b + parity origin = b := by
    rw [parity_origin]
    cases b <;> rfl
  intro i hi
  rw [← hshift, normalize_minimumDisplacements] at hi
  obtain ⟨T, hT, he⟩ := mem_map.mp hi
  have hpair : ({g i, j} : Finset (Fin 9)).map σ.symm.toEmbedding = {transverse i, 0} := by
    rw [← hσg i, ← hσ0]
    simp
  have hEq : T = {g i, j} := (map_injective σ.symm.toEmbedding) (he.trans hpair.symm)
  exact hmissing i (hEq ▸ hT)

open Classical in
private theorem normalize_regular_balanced {C : Finset (Q 9)} (σ : Equiv.Perm (Fin 9))
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) :
    ((hypercube 9).induce ((C.map (normalize σ origin).toEmbedding : Finset (Q 9)) :
      Set (Q 9))).IsRegularOfDegree 3 ∧
      IsBalanced (C.map (normalize σ origin).toEmbedding) := by
  have hflip (x : Q 9) (i : Fin 9) :
      normalize σ origin (flip x i) = flip (normalize σ origin x) (σ.symm i) := by
    simpa only [Equiv.symm_symm] using normalize_flip σ.symm origin x i
  rw [map_eq_image]
  exact HuangBalancedSymmetry.cube_action_regular_balanced
    (normalize σ origin) σ.symm hflip hr hb

open Classical in
/-- Sixteen pure chosen-parity words are impossible when one free axis has no
distance-two displacement with any transverse axis. -/
theorem no_sixteen_pure {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j : Fin 9} (hj : j ∈ univ.map e)
    (hmissing : ∀ i ∉ univ.map e, ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hlargeC : 66 ≤ C.card) (hlargeD : 66 ≤ D.card)
    (hsize : C.card + D.card = 258) (hP : (pureWords C D b g).card = 16) : False := by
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
  have hfull : pureWords C D b g = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [hP, card_univ]
    simp [Q]
  have hsupport (A : Finset (Q 9)) (p : Q 4) :
      p ∈ chosenSupport (A.map E.toEmbedding) b ↔ (bank A g b p).Nonempty := by
    simp only [chosenSupport, mem_filter, mem_univ, true_and]
    rw [normalize_bank σ g hσg, map_nonempty]
  have hcompl (p : Q 4) : p ∈ chosenSupport B b ↔ p ∉ chosenSupport R b := by
    rw [hsupport D p, hsupport C p]
    have hp : p ∈ pureWords C D b g := hfull ▸ mem_univ p
    simp only [pureWords, mem_filter, mem_univ, true_and] at hp
    rcases hp with ⟨hC, hD⟩ | ⟨hC, hD⟩ <;> simp [hC, hD]
  let S := (chosenSupport R b).map cubeMask.symm.toEmbedding
  have hR : chosenSupport R b = S.map cubeMask.toEmbedding := by
    ext p
    simp [S]
  have hB : chosenSupport B b = (univ \ S).map cubeMask.toEmbedding := by
    ext p
    simpa only [mem_map_equiv, mem_sdiff, mem_univ, true_and, S, Equiv.symm_symm,
      Equiv.apply_symm_apply] using hcompl p
  exact Q9SixteenPureExclusion.no_fully_pure hrR hbR hrB hbB hR hB hcontact hsep'
    (by simpa only [R, card_map] using hlargeC) (by simpa only [B, card_map] using hlargeD)
    (by simpa only [R, B, card_map] using hsize)

#print axioms noChosenContact_of_missing_displacements
#print axioms no_sixteen_pure

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureComplete
