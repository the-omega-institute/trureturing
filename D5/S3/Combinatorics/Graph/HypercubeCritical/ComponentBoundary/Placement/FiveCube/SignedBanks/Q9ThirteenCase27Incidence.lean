/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase27Incidence
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case27-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed star row identities give the actual receiver degrees. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27Star
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43LeafIncidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43LeafCounts
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FiveCubeStarSupport

/-! The receiver degrees classify the two-mode star in thirteen-pure Case 27. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27Factors

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsSwitching IsBalanced flip)
open BalancedCubeComponentBoundary (directions regular_directions exterior_even)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9IsotropicHuang (parity)
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9ModThreeTransverseCompression (freeAction freeTwist freeSignAction)
open Q9FiveCubeStarSupport (leaf center pairWord freeAction_center)
open Q9ThirteenCase43LeafCounts (Pair coefficient receiver)
open Q9ThirteenCase27LeafProfiles
  (leafRow centreRow centreDegree axialProfile diagonalProfile remaining_profiles)
open Q9ThirteenCase43Factors (chosenField chosenField_ne_zero)
open private star_twist_support profile pairs chosen_iff from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43LeafIncidence
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private freeNeighbours transverseNeighbours mem_freeNeighbours degree_split from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar
open private freeSignAction_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private freeSignInt from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private freeAction_pair_ne_zero from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FiveCubeStarSupport
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

local notation "𝔽₃" => ZMod 3

private def receiverMask (r : Fin 2) : Mask := ![2, 4] r
private def centreMask (r : Fin 4) : Mask := ![0, 6, 10, 12] r
private def usedMask (k : Fin 4) : Mask := ![3, 5, 0, 6] k

private theorem receiver_parity :
    ∀ (r : Fin 2) (i : Fin 5), parity (lift (leaf i) (cubeMask (receiverMask r))) = true := by
  decide +kernel

private theorem receiver_mask_odd : ∀ r : Fin 2, cubeParity (cubeMask (receiverMask r)) = true := by
  decide +kernel

private theorem free_row_form (r : Fin 2) (a b : 𝔽₃) :
    redMode a b (receiverMask r) =
      (if r = 1 then (-1 : 𝔽₃) else 1) *
        coefficient (leafRow r).1 (a, b) := by
  revert r a b
  decide +kernel

private theorem transverse_row (r : Fin 2) (a b : 𝔽₃) :
    (∑ j : Fin 4, if redMode a b (maskFlip (receiverMask r) j) ≠ 0 then 1 else 0) =
      List.countP (fun k => decide (coefficient k (a, b) ≠ 0)) (leafRow r).2 := by
  revert r a b
  decide +kernel

private theorem transverse_masks_even :
    ∀ (r : Fin 2) (j : Fin 4), cubeParity (cubeMask (maskFlip (receiverMask r) j)) = false := by
  decide +kernel

private theorem used_form (k : Fin 4) (a b : 𝔽₃) :
    redMode a b (usedMask k) =
      (if k = 0 then (1 : 𝔽₃) else -1) * coefficient k (a, b) := by
  revert k a b
  decide +kernel

open Classical in
private theorem leaf_receiver_count {R : Finset (Q 9)} {σ : Q 9 → ℝ} (hs : IsSwitching R σ)
    (x y : Q 5 → 𝔽₃)
    (hx : ∀ u, (∀ i, u ≠ leaf i) → x u = 0)
    (hy : ∀ u, (∀ i, u ≠ leaf i) → y u = 0)
    (hmode : ∀ p : Mask, chosenField R σ (cubeMask p) =
      if cubeParity (cubeMask p) then freeTwist (fun u => redMode (x u) (y u) p)
      else fun u => redMode (x u) (y u) p)
    (i : Fin 5) (r : Fin 2) :
    (directions R (lift (leaf i) (cubeMask (receiverMask r)))).card =
      receiver (profile x y).val (pairs x y i) (leafRow r).1 (leafRow r).2 := by
  let p := receiverMask r
  let f : Q 5 → 𝔽₃ := fun u => coefficient (leafRow r).1 (x u, y u)
  let e : 𝔽₃ := if r = 1 then -1 else 1
  have hf (u : Q 5) (hu : ∀ j, u ≠ leaf j) : f u = 0 := by
    simp only [f, hx _ hu, hy _ hu]
    exact (by decide : ∀ k : Fin 4, coefficient k (0, 0) = 0) _
  have hmode_free : chosenField R σ (cubeMask p) = e • freeTwist f := by
    rw [hmode, if_pos (receiver_mask_odd r), ← map_smul]
    congr 1
    funext u
    simpa only [e, f, p, Pi.smul_apply, smul_eq_mul] using free_row_form r (x u) (y u)
  have hfree (j : Fin 5) :
      lift (flip (leaf i) j) (cubeMask p) ∈ R ↔
        freeAction f (pairWord (i, j)) ≠ 0 := by
    have hpar : parity (lift (flip (leaf i) j) (cubeMask p)) = false := by
      rw [← show flip (lift (leaf i) (cubeMask p)) (j.castAdd 4) =
          lift (flip (leaf i) j) (cubeMask p) from by simp,
        parity_flip, receiver_parity]
      rfl
    rw [chosen_iff hs hpar, hmode_free, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff,
      and_iff_right (show e ≠ 0 by dsimp [e]; split_ifs <;> simp)]
    exact star_twist_support hf _
  have htransverse (j : Fin 4) :
      lift (leaf i) (flip (cubeMask p) j) ∈ R ↔
        redMode (x (leaf i)) (y (leaf i)) (maskFlip p j) ≠ 0 := by
    have hpar : parity (lift (leaf i) (cubeMask (maskFlip p j))) = false := by
      rw [decode_flip, ← show flip (lift (leaf i) (cubeMask p)) (transverse j) =
          lift (leaf i) (flip (cubeMask p) j) from by simp,
        parity_flip, receiver_parity]
      rfl
    rw [← decode_flip, chosen_iff hs hpar, hmode, if_neg (by simp [p, transverse_masks_even])]
  rw [degree_split]
  have hF : (freeNeighbours R (leaf i) (cubeMask p)).card =
      (∑ j : Fin 5, if f (leaf j) ≠ f (leaf i) then 1 else 0) +
      (if (∑ j : Fin 5, f (leaf j)) ≠ 0 then 1 else 0) := by
    simp only [freeNeighbours, directions, card_eq_sum_ones, sum_filter, mem_filter,
      mem_univ, true_and, hfree]
    rw [← sum_erase_add _ _ (mem_univ i)]
    have hi : pairWord (i, i) = center := BalancedCriticalSpectrum.flip_flip center i
    rw [hi, freeAction_center]
    congr 1
    rw [← sum_erase_add _ _ (mem_univ i), if_neg (not_not_intro rfl), add_zero]
    apply sum_congr rfl
    intro j hj
    exact if_congr ((freeAction_pair_ne_zero hf (ne_of_mem_erase hj).symm).trans ne_comm) rfl rfl
  have hT : (transverseNeighbours R (leaf i) (cubeMask p)).card =
      ((leafRow r).2.countP fun k => decide (coefficient k (pairs x y i) ≠ 0)) := by
    simp only [transverseNeighbours, directions, card_eq_sum_ones, sum_filter, mem_filter,
      mem_univ, true_and, htransverse]
    exact transverse_row r (x (leaf i)) (y (leaf i))
  rw [hF, hT]
  simp only [receiver, profile, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem centre_parity : ∀ r : Fin 4,
    parity (lift center (cubeMask (centreMask r))) = true ∧
      cubeParity (cubeMask (centreMask r)) = false := by
  decide +kernel

private theorem centre_transverse_odd : ∀ (r j : Fin 4),
    cubeParity (cubeMask (maskFlip (centreMask r) j)) = true := by
  decide +kernel

private theorem centre_free_form (r : Fin 4) (a b : 𝔽₃) :
    redMode a b (centreMask r) ≠ 0 ↔ coefficient (centreRow r).1 (a, b) ≠ 0 := by
  revert r a b
  decide +kernel

private theorem centre_transverse_row (r : Fin 4) (a b : 𝔽₃) :
    (∑ j : Fin 4, if redMode a b (maskFlip (centreMask r) j) ≠ 0 then 1 else 0) =
      List.countP (fun k => decide (coefficient k (a, b) ≠ 0)) (centreRow r).2 := by
  revert r a b
  decide +kernel

private theorem sum_redMode (p : Mask) (x y : Fin 5 → 𝔽₃) :
    (∑ i, redMode (x i) (y i) p) = redMode (∑ i, x i) (∑ i, y i) p := by
  fin_cases p <;> simp [redMode, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]

private theorem sum_coefficient (k : Fin 4) (x y : Fin 5 → 𝔽₃) :
    (∑ i, coefficient k (x i, y i)) = coefficient k ((∑ i, x i), (∑ i, y i)) := by
  fin_cases k <;> simp [coefficient, sum_add_distrib, sum_sub_distrib]

open Classical in
private theorem centre_receiver_count {R : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching R σ) (x y : Q 5 → 𝔽₃)
    (hx : ∀ u, (∀ i, u ≠ leaf i) → x u = 0)
    (hy : ∀ u, (∀ i, u ≠ leaf i) → y u = 0)
    (hmode : ∀ p : Mask, chosenField R σ (cubeMask p) =
      if cubeParity (cubeMask p) then freeTwist (fun u => redMode (x u) (y u) p)
      else fun u => redMode (x u) (y u) p) (r : Fin 4) :
    (directions R (lift center (cubeMask (centreMask r)))).card =
      centreDegree (profile x y).val (centreRow r).1 (centreRow r).2 := by
  let p := centreMask r
  let sx := ∑ j : Fin 5, x (leaf j)
  let sy := ∑ j : Fin 5, y (leaf j)
  have hf (j : Fin 5) : lift (leaf j) (cubeMask p) ∈ R ↔
      coefficient (centreRow r).1 (pairs x y j) ≠ 0 := by
    have hp : parity (lift (leaf j) (cubeMask p)) = false := by
      rw [← show flip (lift center (cubeMask p)) (j.castAdd 4) =
          lift (leaf j) (cubeMask p) from by simp [leaf],
        parity_flip, (centre_parity r).1]
      rfl
    rw [chosen_iff hs hp, hmode, ite_eq_right (by simp [(centre_parity r).2, p])]
    exact centre_free_form r (x (leaf j)) (y (leaf j))
  have ht (j : Fin 4) : lift center (flip (cubeMask p) j) ∈ R ↔
      redMode sx sy (maskFlip p j) ≠ 0 := by
    let q := maskFlip p j
    have hp : parity (lift center (cubeMask q)) = false := by
      rw [show cubeMask q = flip (cubeMask p) j from decode_flip p j,
        ← show flip (lift center (cubeMask p)) (transverse j) =
          lift center (flip (cubeMask p) j) from by simp,
        parity_flip, (centre_parity r).1]
      rfl
    have hg (u : Q 5) (hu : ∀ i, u ≠ leaf i) : redMode (x u) (y u) q = 0 := by
      rw [hx _ hu, hy _ hu]
      exact (by decide : ∀ k : Mask, redMode 0 0 k = 0) q
    rw [← decode_flip, chosen_iff hs hp, hmode, ite_eq_left (centre_transverse_odd r j),
      star_twist_support hg, freeAction_center, sum_redMode]
  rw [degree_split]
  have hF : (freeNeighbours R center (cubeMask p)).card =
      (univ.filter fun j : Fin 5 => coefficient (centreRow r).1 (pairs x y j) ≠ 0).card := by
    congr 1
    ext j
    rw [mem_freeNeighbours, mem_filter]
    simp only [mem_univ, true_and]
    exact hf j
  have hT : (transverseNeighbours R center (cubeMask p)).card =
      List.countP (fun k => decide (coefficient k (sx, sy) ≠ 0)) (centreRow r).2 := by
    simp only [transverseNeighbours, directions, card_eq_sum_ones, sum_filter, mem_filter,
      mem_univ, true_and, ht]
    exact centre_transverse_row r sx sy
  rw [hF, hT]
  unfold centreDegree
  congr 1
  · rw [card_eq_sum_ones, sum_filter]
    simp only [profile, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  · simp only [centreDegree, profile, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, pairs, sum_coefficient, sx, sy]

open Classical in
private theorem no_odd_overfull {R : Finset (Q 9)}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced R)
    (v : Q 9) : ¬(3 < (directions R v).card ∧ (directions R v).card % 2 = 1) := by
  rintro ⟨hlarge, hodd⟩
  by_cases hv : v ∈ R
  · have hc := regular_directions R hr hv
    omega
  · obtain ⟨n, hn⟩ := exterior_even R hr hb v hv
    omega

open Classical in
/-- The six receiver rows force one of two free-axis orbits for a normalized Case 27. -/
theorem case27_star_profiles {R : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hs : IsSwitching R σ)
    (hR : chosenSupport R false = redSupport.map cubeMask.toEmbedding)
    (x y : Q 5 → 𝔽₃)
    (hx : ∀ u, (∀ i, u ≠ leaf i) → x u = 0)
    (hy : ∀ u, (∀ i, u ≠ leaf i) → y u = 0)
    (hmode : ∀ p : Mask, chosenField R σ (cubeMask p) =
      if cubeParity (cubeMask p) then freeTwist (fun u => redMode (x u) (y u) p)
      else fun u => redMode (x u) (y u) p) :
    (profile x y).val = axialProfile ∨ (profile x y).val = diagonalProfile := by
  have hused (k : Fin 4) : ∃ i : Fin 5, coefficient k (pairs x y i) ≠ 0 := by
    by_contra! h
    have hf : (fun u => redMode (x u) (y u) (usedMask k)) = 0 := by
      funext u
      rw [used_form]
      by_cases hu : ∃ i, u = leaf i
      · obtain ⟨i, rfl⟩ := hu
        rw [show coefficient k (x (leaf i), y (leaf i)) = 0 from h i, mul_zero]
        rfl
      · rw [hx _ (fun i hi => hu ⟨i, hi⟩), hy _ (fun i hi => hu ⟨i, hi⟩)]
        rw [(by decide : ∀ j : Fin 4, coefficient j (0, 0) = 0) k, mul_zero]
        rfl
    have hm : cubeMask (usedMask k) ∈ chosenSupport R false := by
      rw [hR]
      exact mem_map.mpr ⟨usedMask k, (by decide : ∀ j : Fin 4, usedMask j ∈ redSupport) k, rfl⟩
    obtain ⟨u, hu, hp⟩ := mem_chosenSupport_iff.mp hm
    have hn := (chosen_iff hs hp).mp hu
    rw [hmode, hf, map_zero, ite_self] at hn
    exact hn rfl
  refine remaining_profiles (profile x y) (fun k => ?_) (fun r => ?_) (fun a ha r => ?_)
  · obtain ⟨i, hi⟩ := hused k
    exact ⟨pairs x y i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  · dsimp only
    rw [← centre_receiver_count hs x y hx hy hmode]
    exact no_odd_overfull hr ⟨σ, hs⟩ _
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    dsimp only
    rw [← leaf_receiver_count hs x y hx hy hmode]
    exact no_odd_overfull hr ⟨σ, hs⟩ _

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27Factors
