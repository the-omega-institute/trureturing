/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9MonochromaticActualExclusion
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The pure pair at patterns 12 and 134 cannot realize the required bank profiles. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-! Transport of the normalized last-shape exclusion back to the nine-cube. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary

open Finset
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions flip_injective)
open CubeStarParity (no_twelve_thirteen_four)
open private next rowDegree from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarRows
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private coordinateBank_eq_image coordinateBank_card coordinateBank_degree
  opposite_mem_iff_odd coordinateBank_in_star_of_distance_four from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates

open Classical in
private theorem row_filter_card_under_permutation
    (P : Fin 4 → Prop) [DecidablePred P] (σ : Equiv.Perm (Fin 4)) :
    (univ.filter (fun i => P (σ i))).card = (univ.filter P).card := by
  apply card_bij (fun i _ => σ i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
    rw [σ.apply_symm_apply]
    exact (mem_filter.mp hj).2

open Classical in
/-- The 12,134 exclusion applies after any transverse coordinate translation
and permutation. Shell containment is obtained in the original nine-cube
from its distance-four condition. -/
theorem no_balanced_support_on_twelve_thirteen_four
    (D : Finset (Q 9)) (b : Bool)
    (hr : ((D5.S3.Combinatorics.Graph.Hypercube.hypercube 9).induce
      (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbal : BalancedCriticalSpectrum.IsBalanced D)
    (hD : ∀ x ∈ D, (directions D x).card = 3)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (chart : Q 4 ≃ Fin 16) (σ : Equiv.Perm (Fin 4))
    (hchart : ∀ p i, chart (flip p i) = next (chart p) (σ i)) :
    let chosen (m : Fin 16) :=
      (D.filter fun x => cubeParity x = b).filter (fun x => chart (x ∘ g) = m)
    (∀ m ∈ ({0,1,2,3,4,8,13} : Finset (Fin 16)), chosen m = ∅) →
    (chosen 5).card = 3 → (chosen 6).card = 3 → (chosen 12).card ≤ 3 →
    ((chosen 15).card = 5 ∨ (chosen 15).card = 4 ∨
      ((chosen 15).card = 3 ∧ (chosen 12).card = 3)) →
    ((chosen 15).card ≤ 4 → (chosen 7).card = 5) →
    ((chosen 15).card = 3 → (chosen 14).card = 5) →
    (∀ m ∈ ({5,7,14} : Finset (Fin 16)), ∃ c : Q 9, chart (c ∘ g) = m ∧
        ∀ y ∈ chosen m, hammingDist c y = 4) →
    False := by
  intro chosen hZero hA hB hE hProfile hG hF hCross
  let split := fibreCoordinates g e hcover
  let B (m : Fin 16) := coordinateBank D b split (chart.symm m)
  let R (m : Fin 16) := coordinateBank D (!b) split (chart.symm m)
  have hfit (m : Fin 16) :
      (D.filter (fun x => cubeParity x = b)).filter (fun x => x ∘ g = chart.symm m) =
        chosen m := by
    ext x
    simp [chosen, ← chart.apply_eq_iff_eq]
  have hCard (m : Fin 16) : (B m).card = (chosen m).card := by
    change (coordinateBank D b split (chart.symm m)).card = (chosen m).card
    rw [coordinateBank_card, hfit]
  have hEmpty (m : Fin 16) (hm : m ∈ ({0,1,2,3,4,8,13} : Finset (Fin 16))) :
      B m = ∅ :=
    card_eq_zero.mp (by rw [hCard, hZero m hm, card_empty])
  have hTransport (m : Fin 16) (u : Q 5) :
      (univ.filter (fun i : Fin 4 =>
        u ∈ coordinateBank D b split (flip (chart.symm m) i))).card =
        (univ.filter (fun i : Fin 4 => u ∈ B (next m i))).card := by
    have hi (i : Fin 4) : flip (chart.symm m) i = chart.symm (next m (σ i)) := by
      apply chart.injective
      rw [hchart, chart.apply_symm_apply, chart.apply_symm_apply]
    simp_rw [hi]
    change (univ.filter (fun i => u ∈ B (next m (σ i)))).card = _
    exact row_filter_card_under_permutation (fun i => u ∈ B (next m i)) σ
  have hParity (m : Fin 16) (u : Q 5) : u ∈ R m ↔ Odd (rowDegree B m u) := by
    have h := opposite_mem_iff_odd D b hr hbal g e hcover (chart.symm m) u
    change u ∈ R m ↔ Odd ((directions (B m) u).card + _) at h
    rw [hTransport] at h
    exact h
  have hRegular (m : Fin 16) (u : Q 5) (hu : u ∈ R m) : rowDegree B m u = 3 := by
    have h := coordinateBank_degree D b hD g e hcover (chart.symm m) u hu
    change (directions (B m) u).card + _ = 3 at h
    rw [hTransport] at h
    exact h
  have hStar (m : Fin 16) (hm : m ∈ ({5,7,14} : Finset (Fin 16))) :
      ∃ c : Q 5, B m ⊆ univ.image (flip c) := by
    obtain ⟨c, hcm, hdist⟩ := hCross m hm
    refine ⟨fun i => !c (e i), coordinateBank_in_star_of_distance_four D b g e hcover
      (chart.symm m) c ?_ ?_⟩
    · exact chart.injective (hcm.trans (chart.apply_symm_apply m).symm)
    · intro y hy hyp hyproj
      apply hdist y
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hyp⟩,
        (congrArg chart hyproj).trans (chart.apply_symm_apply m)⟩
  have hFull (m : Fin 16) (hm : m ∈ ({5,7,14} : Finset (Fin 16)))
      (hsize : (chosen m).card = 5) : ∃ r : Q 5, B m = univ.image (flip r) := by
    obtain ⟨r, hr⟩ := hStar m hm
    refine ⟨r, eq_of_subset_of_card_le hr ?_⟩
    rw [card_image_of_injective _ (flip_injective r), card_univ, Fintype.card_fin, hCard, hsize]
  obtain ⟨c, hc⟩ := hStar 5 (by decide)
  exact no_twelve_thirteen_four B R (hEmpty 0 (by decide)) (hEmpty 1 (by decide))
    (hEmpty 2 (by decide)) (hEmpty 3 (by decide)) (hEmpty 4 (by decide))
    (hEmpty 8 (by decide)) (hEmpty 13 (by decide)) hParity hRegular c hc
    (by rwa [hCard]) (by rwa [hCard]) (by rwa [hCard])
    (by simpa only [hCard] using hProfile)
    (fun hcap => hFull 7 (by decide) (hG (by simpa only [hCard] using hcap)))
    (fun hcap => hFull 14 (by decide) (hF (by simpa only [hCard] using hcap)))

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement

open Finset
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions)
open Q9MonochromaticProfiles (Mask normalizeAt mixedList profileTable cubeMask)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9InactiveContactFibre (sameFibre)
open private five_axis_cross_distance from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private translate translate_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.Translation.HuangTranslationObstruction
open private encode_flip relabel relabel_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

private theorem normalized_flip (z : Q 4) (σ : Equiv.Perm (Fin 4)) (p : Q 4) (i : Fin 4) :
    normalizeAt z σ (flip p i) =
      Q9MonochromaticProfiles.maskFlip (normalizeAt z σ p) (σ i) := by
  change relabel σ (cubeMask.symm (translate z (flip p i))) = _
  rw [translate_flip, encode_flip, relabel_flip]
  rfl

open Classical in
/-- The count profiles of the extra pure pair 12 and 134 are impossible in
the original nine-cube contact geometry. -/
theorem no_last_shape_of_count_profile {C D : Finset (Q 9)} (b : Bool)
    (hr : ((D5.S3.Combinatorics.Graph.Hypercube.hypercube 9).induce
      (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbal : BalancedCriticalSpectrum.IsBalanced D)
    (hD : ∀ x ∈ D, (directions D x).card = 3)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (z : Q 4) (σ : Equiv.Perm (Fin 4)) :
    let chart := normalizeAt z σ
    let chosen (S : Finset (Q 9)) (m : Mask) :=
      (S.filter (fun x => Q9IsotropicHuang.parity x = b)).filter
        (fun x => chart (x ∘ g) = m)
    (∀ m ∈ ({0,1,2,3,4,8,13} : Finset Mask), chosen D m = ∅) →
    (∀ m ∈ ({5,7,14} : Finset Mask), (chosen C m).Nonempty) →
    ((mixedList 3 13).map (fun m => (chosen D m).card) ∈ profileTable 3 13) →
    False := by
  intro chart chosen hzero hpos hcounts
  let d (m : Mask) := (chosen D m).card
  have hlist : [d 5,d 6,d 7,d 9,d 10,d 11,d 12,d 14,d 15] ∈ profileTable 3 13 := by
    change (mixedList 3 13).map d ∈ _ at hcounts
    simpa only [show mixedList 3 13 = [5,6,7,9,10,11,12,14,15] from by decide,
      List.map_cons, List.map_nil] using hcounts
  have hcase : d 5 = 3 ∧ d 6 = 3 ∧ d 12 ≤ 3 ∧
      (d 15 = 5 ∨ d 15 = 4 ∨ (d 15 = 3 ∧ d 12 = 3)) ∧
      (d 15 ≤ 4 → d 7 = 5) ∧ (d 15 = 3 → d 14 = 5) := by
    simp [profileTable] at hlist
    rcases hlist with h | h | h | h
    all_goals
      obtain ⟨ha,hb,hg,_,_,_,he,hf,hz⟩ := h
      omega
  obtain ⟨ha,hb,he,hz,hg,hf⟩ := hcase
  refine no_balanced_support_on_twelve_thirteen_four D b hr hbal hD g e hcover
    chart σ (normalized_flip z σ) hzero ha hb he hz hg hf ?_
  intro m hm
  obtain ⟨c, hc⟩ := hpos m hm
  obtain ⟨hc', hcm⟩ := mem_filter.mp hc
  obtain ⟨hcC, hcb⟩ := mem_filter.mp hc'
  refine ⟨c, hcm, ?_⟩
  intro y hy
  obtain ⟨hy', hym⟩ := mem_filter.mp hy
  obtain ⟨hyD, hyb⟩ := mem_filter.mp hy'
  have hmatch : c ∘ g = y ∘ g := chart.injective (hcm.trans hym.symm)
  have hsame : sameFibre (univ.map e) c y := by
    intro k hk
    obtain ⟨i, rfl⟩ := (hcover k).mp hk
    exact congrFun hmatch.symm i
  exact five_axis_cross_distance b c _ (by simp) hsep hmask hcC hyD hcb hyb
    (fun _ _ => rfl) hsame

open Classical in
/-- Use the purity and count classification to exclude the pair 12 and 134. -/
theorem no_last_shape_of_classified_pure_set {C D : Finset (Q 9)} (b : Bool)
    (hr : ((D5.S3.Combinatorics.Graph.Hypercube.hypercube 9).induce
      (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbal : BalancedCriticalSpectrum.IsBalanced D)
    (hD : ∀ x ∈ D, (directions D x).card = 3)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬T ⊆ univ.map e)
    (p : Q 4) (σ : Equiv.Perm (Fin 4)) (P : Finset (Q 4)) :
    let chart := normalizeAt p σ
    let bank (S : Finset (Q 9)) (q : Q 4) :=
      (S.filter (fun x => Q9IsotropicHuang.parity x = b)).filter (fun x => x ∘ g = q)
    P.map chart.toEmbedding = Q9MonochromaticProfiles.pure 3 13 →
    (∀ q ∈ P, bank D q = ∅) →
    (∀ q ∉ P, (bank C q).Nonempty) →
    ((mixedList 3 13).map (fun m => (bank D (chart.symm m)).card) ∈ profileTable 3 13) →
    False := by
  intro chart bank hPmap hmono hC hProfile
  let chosen (S : Finset (Q 9)) (m : Fin 16) :=
    (S.filter (fun x => Q9IsotropicHuang.parity x = b)).filter (fun x => chart (x ∘ g) = m)
  have hchosen (S : Finset (Q 9)) (m : Fin 16) :
      chosen S m = bank S (chart.symm m) := by
    ext x
    simp only [chosen, bank, mem_filter]
    change (x ∈ S ∧ Q9IsotropicHuang.parity x = b) ∧ chart (x ∘ g) = m ↔
      (x ∈ S ∧ Q9IsotropicHuang.parity x = b) ∧ x ∘ g = chart.symm m
    constructor
    · rintro ⟨hx, hm⟩
      exact ⟨hx, chart.injective (hm.trans (chart.apply_symm_apply m).symm)⟩
    · rintro ⟨hx, hm⟩
      exact ⟨hx, (congrArg chart hm).trans (chart.apply_symm_apply m)⟩
  have hclass (m : Fin 16) :
      chart.symm m ∈ P ↔ m ∈ Q9MonochromaticProfiles.pure 3 13 := by
    have hmem : m ∈ P.map chart.toEmbedding ↔ chart.symm m ∈ P := by
      constructor
      · intro hm
        obtain ⟨q, hq, hqm⟩ := mem_map.mp hm
        have he : chart.symm m = q := by
          rw [← show chart q = m from hqm, chart.symm_apply_apply]
        exact he.symm ▸ hq
      · intro hm
        exact mem_map.mpr ⟨_, hm, chart.apply_symm_apply m⟩
    rw [show P.map chart.toEmbedding = Q9MonochromaticProfiles.pure 3 13 from hPmap] at hmem
    exact hmem.symm
  apply no_last_shape_of_count_profile b hr hbal hD g e hcover hsep hinside p σ
  · intro m hm
    change chosen D m = ∅
    rw [hchosen]
    apply hmono
    apply (hclass m).mpr
    exact (show ∀ m ∈ ({0,1,2,3,4,8,13} : Finset (Fin 16)),
      m ∈ Q9MonochromaticProfiles.pure 3 13 by decide) m hm
  · intro m hm
    change (chosen C m).Nonempty
    rw [hchosen]
    have hnP : chart.symm m ∉ P := fun h =>
      (show ∀ m ∈ ({5,7,14} : Finset (Fin 16)),
        m ∉ Q9MonochromaticProfiles.pure 3 13 by decide) m hm ((hclass m).mp h)
    exact hC _ hnP
  · change (Q9MonochromaticProfiles.mixedList 3 13).map
      (fun m => (chosen D m).card) ∈ Q9MonochromaticProfiles.profileTable 3 13
    simp only [hchosen]
    exact hProfile

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
