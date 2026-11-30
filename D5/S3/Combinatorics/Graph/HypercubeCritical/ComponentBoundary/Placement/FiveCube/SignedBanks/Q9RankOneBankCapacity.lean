import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FreeTwistShellBound
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedSplitParity

/-! Complete rank-one chosen-support shortenings transport a common free field
across each occupied transverse parity, giving a joint geometric capacity bound. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9RankOneBankCapacity

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff_bankVector)
open Q9IsotropicHuang (parity)
open Q9TransverseSelfDual (code mem_code)
open Q9TransverseEdgeProfile (bank)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9ModThreeTransverseCompression (freeTwist freeTwist_involutive twistBanks
  exists_mod_three_transverse_eigenvector)
open Q9FreeTwistShellBound (joint_free_capacity)
open private column_fixed line_ratios raw_sites raw_sites_card raw_sites_nonempty cross_dist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedSplitParity
open private sites mem_sites from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9MixedParityPlane
open private bankMod from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private finrank_puncture_shorten_self from D5.S3.LinearAlgebra.DiagonalCodeShortening
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum

local notation "𝔽₃" => ZMod 3
local notation "V" => (Q 5 → 𝔽₃)

open Classical in
private theorem bank_ratio {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (hline : finrank 𝔽₃ (shorten code (chosenSupport C b)) = 1)
    {p q : Q 4} (hp : p ∈ chosenSupport C b) (hq : q ∈ chosenSupport C b) :
    ∃ a : 𝔽₃, a ≠ 0 ∧ bankMod C σ b q =
      a • (if cubeParity q = cubeParity p then bankMod C σ b p
        else freeTwist (bankMod C σ b p)) := by
  let S := chosenSupport C b
  let f := bankMod C σ b
  obtain ⟨x, hxp, hxzero, hxrow⟩ :=
    exists_mod_three_transverse_eigenvector hr ⟨σ, hs⟩ p hp
  obtain ⟨y, hyq, hyzero, hyrow⟩ :=
    exists_mod_three_transverse_eigenvector hr ⟨σ, hs⟩ q hq
  have hrank : finrank 𝔽₃ (shortenedRestriction code S S) = 1 :=
    (finrank_puncture_shorten_self code S).trans hline
  obtain ⟨a, ha, hratio⟩ := line_ratios hp hq hrank hxp hyq
    (mem_shorten.mpr ⟨(mem_code x).mpr hxrow, hxzero⟩)
    (mem_shorten.mpr ⟨(mem_code y).mpr hyrow, hyzero⟩)
  have hnorm : twistBanks f q = a • twistBanks f p := by
    funext u
    have h := column_fixed (b := b) hr hs u
    exact hratio _ (mem_shorten.mpr ⟨(mem_code _).mpr h.2, h.1⟩)
  let T : Module.End 𝔽₃ V := if cubeParity p then freeTwist else LinearMap.id
  have hT (s : Q 4) : T (twistBanks f s) =
      if cubeParity s = cubeParity p then f s else freeTwist (f s) := by
    cases hp' : cubeParity p <;> cases hs' : cubeParity s <;>
      simp [T, twistBanks, hp', hs'] <;> exact freeTwist_involutive (f s)
  have h := congrArg (fun v : V => T v) hnorm
  change T (twistBanks f q) = T (a • twistBanks f p) at h
  rw [hT, map_smul, hT, ite_eq_left rfl] at h
  refine ⟨a, ha, ?_⟩
  change f q = a • (if cubeParity q = cubeParity p then f p else freeTwist (f p))
  by_cases he : cubeParity q = cubeParity p
  · simpa only [ite_eq_left he] using h
  · have ht := congrArg (fun v : V => freeTwist v) h
    simp only [ite_eq_right he, map_smul] at ht ⊢
    rw [freeTwist_involutive (f q)] at ht
    exact ht

open Classical in
private theorem chosen_card_eq {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (hline : finrank 𝔽₃ (shorten code (chosenSupport C b)) = 1)
    {p : Q 4} (hp : p ∈ chosenSupport C b) :
    (C.filter fun x => parity x = b).card =
      ((chosenSupport C b).filter fun q => cubeParity q = cubeParity p).card *
        (sites (bankMod C σ b p)).card +
      ((chosenSupport C b).filter fun q => cubeParity q ≠ cubeParity p).card *
        (sites (freeTwist (bankMod C σ b p))).card := by
  let S := chosenSupport C b
  let f := bankMod C σ b p
  let n (q : Q 4) := (bank C transverse b q).card
  have hsize (q : Q 4) (hq : q ∈ S) :
      n q = if cubeParity q = cubeParity p then (sites f).card
        else (sites (freeTwist f)).card := by
    obtain ⟨a, ha, he⟩ := bank_ratio hr hs hline hp hq
    change (bank C transverse b q).card = _
    rw [← raw_sites_card hs q, he]
    have hsmul (g : V) : sites (a • g) = sites g := by
      ext u
      simp only [mem_sites, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
      exact and_iff_right ha
    rw [hsmul]
    split <;> rfl
  have hsum : (∑ q : Q 4, n q) = (C.filter fun x => parity x = b).card :=
    (card_eq_sum_card_fiberwise (f := fun x : Q 9 => x ∘ transverse)
      (s := C.filter fun x => parity x = b) (t := (univ : Finset (Q 4)))
      (fun _ _ => mem_univ _)).symm
  have hrestrict : ∑ q ∈ S, n q = ∑ q : Q 4, n q := by
    apply sum_subset (subset_univ _)
    intro q _ hq
    have hn : ¬ (bank C transverse b q).Nonempty := by
      simpa [S, chosenSupport] using hq
    simp [n, not_nonempty_iff_eq_empty.mp hn]
  rw [← hsum, ← hrestrict, ← sum_filter_add_sum_filter_not S
    (fun q => cubeParity q = cubeParity p) n]
  have hs' : ∑ q ∈ S.filter (fun q => cubeParity q = cubeParity p), n q =
      (S.filter fun q => cubeParity q = cubeParity p).card * (sites f).card := by
    apply sum_const_nat
    intro q hq
    rw [hsize q (mem_filter.mp hq).1, ite_eq_left (mem_filter.mp hq).2]
  have ho' : ∑ q ∈ S.filter (fun q => ¬ cubeParity q = cubeParity p), n q =
      (S.filter fun q => cubeParity q ≠ cubeParity p).card * (sites (freeTwist f)).card := by
    apply sum_const_nat
    intro q hq
    rw [hsize q (mem_filter.mp hq).1, ite_eq_right (mem_filter.mp hq).2]
  rw [hs', ho']

open Classical in
/-- For two cubic balanced components with a common chosen bank, cross distances
four within banks, rank-one complete shortened transverse codes, and the indicated
active transverse parity distributions, the joint chosen occupancy is at most 100. -/
theorem chosen_capacity_of_rank_one {R B : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements R B b 2, ¬ T ⊆ univ.map free)
    (hpR : p ∈ chosenSupport R b) (hpB : p ∈ chosenSupport B b)
    (hlineR : finrank 𝔽₃ (shorten code (chosenSupport R b)) = 1)
    (hlineB : finrank 𝔽₃ (shorten code (chosenSupport B b)) = 1)
    (hsameR : ((chosenSupport R b).filter fun q => cubeParity q = cubeParity p).card ≤ 6)
    (hsameB : ((chosenSupport B b).filter fun q => cubeParity q = cubeParity p).card ≤ 6)
    (hotherR : ((chosenSupport R b).filter fun q => cubeParity q ≠ cubeParity p).card ≤ 4)
    (hotherB : ((chosenSupport B b).filter fun q => cubeParity q ≠ cubeParity p).card ≤ 4) :
    (R.filter fun x => parity x = b).card + (B.filter fun x => parity x = b).card ≤ 100 := by
  obtain ⟨σ, hσ⟩ := hR
  obtain ⟨τ, hτ⟩ := hB
  have hcapR := Nat.add_le_add
    (Nat.mul_le_mul_right (sites (bankMod R σ b p)).card hsameR)
    (Nat.mul_le_mul_right (sites (freeTwist (bankMod R σ b p))).card hotherR)
  have hcapB := Nat.add_le_add
    (Nat.mul_le_mul_right (sites (bankMod B τ b p)).card hsameB)
    (Nat.mul_le_mul_right (sites (freeTwist (bankMod B τ b p))).card hotherB)
  rw [chosen_card_eq hr hσ hlineR hpR, chosen_card_eq hb hτ hlineB hpB]
  have hcross (u v : Q 5) (hu : bankMod R σ b p u ≠ 0) (hv : bankMod B τ b p v ≠ 0) :
      hammingDist u v = 4 :=
    cross_dist hsep hmask ((raw_sites hσ p u).mp (mem_sites.mpr hu))
      ((raw_sites hτ p v).mp (mem_sites.mpr hv))
  obtain ⟨hraw, htwist⟩ := joint_free_capacity (raw_sites_nonempty hσ hpR)
    (raw_sites_nonempty hτ hpB) hcross
  change (sites (bankMod R σ b p)).card + (sites (bankMod B τ b p)).card ≤ 6 at hraw
  change (sites (freeTwist (bankMod R σ b p))).card +
    (sites (freeTwist (bankMod B τ b p))).card ≤ 16 at htwist
  omega

#print axioms chosen_capacity_of_rank_one

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9RankOneBankCapacity
