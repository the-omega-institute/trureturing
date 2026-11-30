/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase43LeafIncidence
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case43-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The leaf receiver degree decomposes into centre, double flip, and transverse terms. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Factors
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43LeafCounts
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FiveCubeStarSupport

/-! The six receiver rows that forbid a full red two-mode star in Case 43. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase43Factors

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
open Q9ThirteenCase43LeafCounts (Pair coefficient receiver row exists_odd_overfull)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private freeNeighbours transverseNeighbours degree_split from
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

private def receiverMask (r : Fin 6) : Mask := ![11, 13, 8, 2, 4, 7] r
private def usedMask (k : Fin 4) : Mask := ![3, 5, 0, 2] k

private theorem star_twist_support {f : Q 5 → 𝔽₃}
    (hf : ∀ u, (∀ i, u ≠ leaf i) → f u = 0) (u : Q 5) :
    freeTwist f u ≠ 0 ↔ freeAction f u ≠ 0 := by
  have hs : freeSignAction f = -f := by
    funext v
    rw [freeSignAction_apply, Pi.neg_apply]
    by_cases hv : ∃ i, v = leaf i
    · obtain ⟨i, rfl⟩ := hv
      have hsign : ∀ j : Fin 5, (freeSignInt (leaf j) : 𝔽₃) = -1 := by decide +kernel
      rw [hsign, neg_one_mul]
    · rw [hf _ (fun i hi => hv ⟨i, hi⟩), mul_zero, neg_zero]
  change freeAction (freeSignAction f) u ≠ 0 ↔ _
  rw [hs, map_neg, Pi.neg_apply, neg_ne_zero]

private theorem receiver_parity :
    ∀ (r : Fin 6) (i : Fin 5), parity (lift (leaf i) (cubeMask (receiverMask r))) = true := by
  decide +kernel

private theorem receiver_mask_odd : ∀ r : Fin 6, cubeParity (cubeMask (receiverMask r)) = true := by
  decide +kernel

private theorem free_row_form (r : Fin 6) (a b : 𝔽₃) :
    redMode a b (receiverMask r) =
      (if r = 1 ∨ r = 2 ∨ r = 5 then (-1 : 𝔽₃) else 1) *
        coefficient (row r).1 (a, b) := by
  revert r a b
  decide +kernel

private theorem transverse_row (r : Fin 6) (a b : 𝔽₃) :
    (∑ j : Fin 4, if redMode a b (maskFlip (receiverMask r) j) ≠ 0 then 1 else 0) =
      List.countP (fun k => decide (coefficient k (a, b) ≠ 0)) (row r).2 := by
  revert r a b
  decide +kernel

private theorem transverse_masks_even :
    ∀ (r : Fin 6) (j : Fin 4), cubeParity (cubeMask (maskFlip (receiverMask r) j)) = false := by
  decide +kernel

private theorem used_form (k : Fin 4) (a b : 𝔽₃) :
    redMode a b (usedMask k) =
      (if k = 0 then (-1 : 𝔽₃) else 1) * coefficient k (a, b) := by
  revert k a b
  decide +kernel

private def pairs (x y : Q 5 → 𝔽₃) : Fin 5 → Pair :=
  fun i => (x (leaf i), y (leaf i))

private def profile (x y : Q 5 → 𝔽₃) : Sym Pair 5 :=
  ⟨List.ofFn (pairs x y), by simp⟩

open Classical in
private theorem chosen_iff {C : Finset (Q 9)} {σ : Q 9 → ℝ} (hs : IsSwitching C σ)
    {u : Q 5} {p : Mask} (hp : parity (lift u (cubeMask p)) = false) :
    lift u (cubeMask p) ∈ C ↔ chosenField C σ (cubeMask p) u ≠ 0 := by
  rw [chosenField_ne_zero hs, mem_bank, lift_transverse]
  simp [hp]

open Classical in
private theorem leaf_receiver_count {R : Finset (Q 9)} {σ : Q 9 → ℝ} (hs : IsSwitching R σ)
    (x y : Q 5 → 𝔽₃)
    (hx : ∀ u, (∀ i, u ≠ leaf i) → x u = 0)
    (hy : ∀ u, (∀ i, u ≠ leaf i) → y u = 0)
    (hmode : ∀ p : Mask, chosenField R σ (cubeMask p) =
      if cubeParity (cubeMask p) then freeTwist (fun u => redMode (x u) (y u) p)
      else fun u => redMode (x u) (y u) p)
    (i : Fin 5) (r : Fin 6) :
    (directions R (lift (leaf i) (cubeMask (receiverMask r)))).card =
      receiver (profile x y).val (pairs x y i) (row r).1 (row r).2 := by
  let p := receiverMask r
  let f : Q 5 → 𝔽₃ := fun u => coefficient (row r).1 (x u, y u)
  let e : 𝔽₃ := if r = 1 ∨ r = 2 ∨ r = 5 then -1 else 1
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
      ((row r).2.countP fun k => decide (coefficient k (pairs x y i) ≠ 0)) := by
    simp only [transverseNeighbours, directions, card_eq_sum_ones, sum_filter, mem_filter,
      mem_univ, true_and, htransverse]
    exact transverse_row r (x (leaf i)) (y (leaf i))
  rw [hF, hT]
  simp only [receiver, profile, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  rfl

open Classical in
/-- A full nine-bank red support cannot have its two parameter fields supported
on the five leaves simultaneously. -/
theorem no_red_two_mode_star {R : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hs : IsSwitching R σ)
    (hR : chosenSupport R false = redSupport.map cubeMask.toEmbedding)
    (x y : Q 5 → 𝔽₃)
    (hx : ∀ u, (∀ i, u ≠ leaf i) → x u = 0)
    (hy : ∀ u, (∀ i, u ≠ leaf i) → y u = 0)
    (hmode : ∀ p : Mask, chosenField R σ (cubeMask p) =
      if cubeParity (cubeMask p) then freeTwist (fun u => redMode (x u) (y u) p)
      else fun u => redMode (x u) (y u) p) : False := by
  have hused (k : Fin 4) : ∃ i : Fin 5, coefficient k (pairs x y i) ≠ 0 := by
    by_contra! h
    have hfield : (fun u => redMode (x u) (y u) (usedMask k)) = 0 := by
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
    rw [hmode, hfield, map_zero, ite_self] at hn
    exact hn rfl
  have hprofile (k : Fin 4) : ∃ a ∈ (profile x y).val, coefficient k a ≠ 0 := by
    obtain ⟨i, hi⟩ := hused k
    exact ⟨pairs x y i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  obtain ⟨a, ha, r, hlarge, hodd⟩ := exists_odd_overfull (profile x y) hprofile
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  let v := lift (leaf i) (cubeMask (receiverMask r))
  have he := leaf_receiver_count hs x y hx hy hmode i r
  change (directions R v).card = _ at he
  rw [← he] at hlarge hodd
  by_cases hv : v ∈ R
  · have hc := regular_directions R hr hv
    omega
  · have hc := exterior_even R hr (show IsBalanced R from ⟨σ, hs⟩) v hv
    obtain ⟨n, hn⟩ := hc
    omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase43Factors
