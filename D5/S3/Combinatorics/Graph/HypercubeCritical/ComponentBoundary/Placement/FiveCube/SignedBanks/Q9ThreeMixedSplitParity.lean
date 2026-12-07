/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThreeMixedSplitParity
   generality: G
   mirror-B: none(waiver:lean-only-research-delivery)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three covering mixed banks must share a transverse parity. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9MixedParityPlane
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedCodeDuality

/-! A full three-bank overlap cannot split the transverse parity. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThreeMixedSplitParity

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff_bankVector)
open Q9IsotropicHuang (parity)
open Q9ModThreeRowCovariance (huangRow)
open Q9TransverseSelfDual (code mem_code)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9ModThreeTransverseCompression (freeTwist freeTwist_involutive twistBanks transverseAction
  bank_annihilation_iff exists_mod_three_transverse_eigenvector)
open Q9ThreeMixedCodeDuality (mixed_restrictions nonzero_row_of_mixed_line)
open Q9MixedParityPlane (opposing_singleton_of_split_plane)
open private sites mem_sites from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9MixedParityPlane
open private bankMod bankMod_ne_zero bankMod_annihilation twistBanks_ne_zero transverseAction_apply
  from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private bank_card_eq_free_words bankVector_ne_zero_iff_mem_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence
open private impossible_singleton_of_twist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedExclusion
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private five_axis_cross_distance from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum

local notation "𝔽₃" => ZMod 3
local notation "restrictCode" => D5.S3.LinearAlgebra.DiagonalCodeShortening.restrict

open Classical in
private theorem column_fixed {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (u : Q 5) :
    let g := twistBanks (bankMod C σ b)
    (∀ s ∉ chosenSupport C b, g s u = 0) ∧
      (∀ s, huangRow (fun t => g t u) s = g s u) := by
  let f := bankMod C σ b
  let g := twistBanks f
  have he : ∀ s, transverseAction g s = g s :=
    (bank_annihilation_iff f).mp (bankMod_annihilation hr hs)
  refine ⟨fun s hn => ?_, fun s => ?_⟩
  · by_contra hz
    have hg : g s ≠ 0 := fun hh => hz (congrFun hh u)
    have hf := (twistBanks_ne_zero f s).mp hg
    apply hf
    funext v
    by_contra hv
    exact hn ((mem_chosenSupport_iff_bankVector hs).mpr
      ⟨v, (bankMod_ne_zero hs b s v).mp hv⟩)
  · simpa only [huangRow, transverseAction_apply] using congrFun (he s) u

open Classical in
private theorem line_ratios {S M : Finset (Q 4)} {p q : Q 4}
    (hp : p ∈ M) (hq : q ∈ M)
    (hline : finrank 𝔽₃ (shortenedRestriction code S M) = 1)
    {x y : Q 4 → 𝔽₃}
    (hxp : x p ≠ 0) (hyq : y q ≠ 0)
    (hx : x ∈ shorten code S) (hy : y ∈ shorten code S) :
    ∃ a : 𝔽₃, a ≠ 0 ∧ ∀ z ∈ shorten code S, z q = a * z p := by
  let A := shortenedRestriction code S M
  let X : A := ⟨restrictCode M x, ⟨x, hx, rfl⟩⟩
  have hX : X ≠ 0 := by
    intro h
    exact hxp (congrArg (fun t : A => t.val ⟨p, hp⟩) h)
  let Y : A := ⟨restrictCode M y, ⟨y, hy, rfl⟩⟩
  obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' X hX).mp hline Y
  have hxq : x q ≠ 0 := by
    intro h
    have hq' : k * x q = y q := congrArg (fun z : A => z.val ⟨q, hq⟩) hk
    exact hyq (by simpa only [h, mul_zero] using hq'.symm)
  let a := x q / x p
  refine ⟨a, div_ne_zero hxq hxp, fun z hz => ?_⟩
  let Z : A := ⟨restrictCode M z, ⟨z, hz, rfl⟩⟩
  obtain ⟨l, hl⟩ := (finrank_eq_one_iff_of_nonzero' X hX).mp hline Z
  have hp' : l * x p = z p := congrArg (fun t : A => t.val ⟨p, hp⟩) hl
  have hq' : l * x q = z q := congrArg (fun t : A => t.val ⟨q, hq⟩) hl
  rw [← hp', ← hq', mul_left_comm, show a * x p = x q from div_mul_cancel₀ _ hxp]

private theorem same_bank_dist (p : Q 4) (u v : Q 5) :
    hammingDist (lift u p) (lift v p) = hammingDist u v := by
  unfold hammingDist
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_add (a := 5) (b := 4)]
  simp only [lift, Fin.append_left, Fin.append_right, ne_eq, not_true_eq_false,
    ite_false, sum_const_zero, add_zero]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

open Classical in
private theorem raw_sites {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hs : IsSwitching C σ) (s : Q 4) (u : Q 5) :
    u ∈ sites (bankMod C σ b s) ↔ lift u s ∈ bank C transverse b s :=
  mem_sites.trans ((bankMod_ne_zero hs b s u).trans (bankVector_ne_zero_iff_mem_bank hs b s u))

open Classical in
private theorem raw_sites_card {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hs : IsSwitching C σ) (s : Q 4) :
    (sites (bankMod C σ b s)).card = (bank C transverse b s).card := by
  rw [bank_card_eq_free_words]
  congr 1
  ext u
  exact (raw_sites hs s u).trans (by simp)

open Classical in
private theorem raw_sites_nonempty {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool} {s : Q 4}
    (hs : IsSwitching C σ) (hm : s ∈ chosenSupport C b) :
    (sites (bankMod C σ b s)).Nonempty := by
  obtain ⟨u, hu⟩ := (mem_chosenSupport_iff_bankVector hs).mp hm
  exact ⟨u, mem_sites.mpr ((bankMod_ne_zero hs b s u).mpr hu)⟩

private theorem cross_dist {C D : Finset (Q 9)} {b : Bool} {s : Q 4}
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    {u v : Q 5} (hu : lift u s ∈ bank C transverse b s)
    (hv : lift v s ∈ bank D transverse b s) : hammingDist u v = 4 := by
  classical
  let z := lift (fun _ => false) s
  have hcover : ∀ j, j ∉ univ.map free ↔ ∃ i, transverse i = j := by decide +kernel
  have hC := Q9TransverseEdgeProfile.bank_eq_parityBank C transverse free hcover b s
    (lift_transverse (fun _ => false) s)
  have hD := Q9TransverseEdgeProfile.bank_eq_parityBank D transverse free hcover b s
    (lift_transverse (fun _ => false) s)
  rw [hC] at hu
  rw [hD] at hv
  have ⟨huC, huF, hub⟩ := mem_parityBank.mp hu
  have ⟨hvD, hvF, hvb⟩ := mem_parityBank.mp hv
  rw [← same_bank_dist s]
  exact five_axis_cross_distance b z (univ.map free) (by simp) hsep hmask huC hvD hub hvb huF hvF

set_option maxHeartbeats 1000000 in
open Classical in
private theorem no_split_of_line {R B : Finset (Q 9)} {b : Bool} {p q r : Q 4}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hcover : chosenSupport R b ∪ chosenSupport B b = univ)
    (hM : chosenSupport R b ∩ chosenSupport B b = {p, q, r})
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpar : cubeParity p = cubeParity q) (hdiff : cubeParity p ≠ cubeParity r)
    (hline : finrank 𝔽₃ (shortenedRestriction code (chosenSupport R b)
      (chosenSupport R b ∩ chosenSupport B b)) = 1)
    (hdist : ∀ (s : Q 4) (u v : Q 5), lift u s ∈ bank R transverse b s →
      lift v s ∈ bank B transverse b s → hammingDist u v = 4) : False := by
  obtain ⟨a, d, e, _, _, he, hbRow⟩ :=
    nonzero_row_of_mixed_line hr hR hcover hM hpq hpr hqr hline
  let M := chosenSupport R b ∩ chosenSupport B b
  have hp : p ∈ M := by simp [M, hM]
  have hq : q ∈ M := by simp [M, hM]
  have hr' : r ∈ M := by simp [M, hM]
  obtain ⟨x, hxp, hxz, hxe⟩ := exists_mod_three_transverse_eigenvector hr hR p (mem_inter.mp hp).1
  obtain ⟨y, hyq, hyz, hye⟩ := exists_mod_three_transverse_eigenvector hr hR q (mem_inter.mp hq).1
  obtain ⟨z, hzr, hzz, hze⟩ := exists_mod_three_transverse_eigenvector hr hR r (mem_inter.mp hr').1
  have hx := mem_shorten.mpr ⟨(mem_code x).mpr hxe, hxz⟩
  have hy := mem_shorten.mpr ⟨(mem_code y).mpr hye, hyz⟩
  have hz := mem_shorten.mpr ⟨(mem_code z).mpr hze, hzz⟩
  obtain ⟨k, hk, hK⟩ := line_ratios hp hq hline hxp hyq hx hy
  obtain ⟨l, hl, hL⟩ := line_ratios hp hr' hline hxp hzr hx hz
  obtain ⟨σ, hσ⟩ := hR
  obtain ⟨τ, hτ⟩ := hB
  let f := bankMod R σ b
  let g := bankMod B τ b
  have hK' : twistBanks f q = k • twistBanks f p := by
    funext u
    have h := column_fixed (b := b) hr hσ u
    exact hK _ (mem_shorten.mpr ⟨(mem_code _).mpr h.2, h.1⟩)
  have hL' : twistBanks f r = l • twistBanks f p := by
    funext u
    have h := column_fixed (b := b) hr hσ u
    exact hL _ (mem_shorten.mpr ⟨(mem_code _).mpr h.2, h.1⟩)
  have hbNorm : a • twistBanks g p + d • twistBanks g q + e • twistBanks g r = 0 := by
    funext u
    have h := column_fixed (b := b) hb hτ u
    exact hbRow _ h.1 h.2
  have hs : f q = k • f p ∧ f r = l • freeTwist (f p) ∧
      a • g p + d • g q + e • freeTwist (g r) = 0 := by
    have hparity : (cubeParity p = false ∧ cubeParity q = false ∧ cubeParity r = true) ∨
        (cubeParity p = true ∧ cubeParity q = true ∧ cubeParity r = false) := by
      have hcases : ∀ a b c : Bool, a = b → a ≠ c →
          (a = false ∧ b = false ∧ c = true) ∨
          (a = true ∧ b = true ∧ c = false) := by decide +kernel
      exact hcases _ _ _ hpar hdiff
    rcases hparity with ⟨hp', hq', hr''⟩ | ⟨hp', hq', hr''⟩
    · simp only [twistBanks, hp', hq', hr'', ite_true, ite_false, Bool.false_eq_true]
        at hK' hL' hbNorm
      have hh := congrArg (fun v : Q 5 → 𝔽₃ => freeTwist v) hL'
      change freeTwist (freeTwist (f r)) = freeTwist (l • f p) at hh
      rw [freeTwist_involutive, map_smul] at hh
      exact ⟨hK', hh, hbNorm⟩
    · simp only [twistBanks, hp', hq', hr'', ite_true, ite_false, Bool.false_eq_true]
        at hK' hL' hbNorm
      have hh := congrArg (fun v : Q 5 → 𝔽₃ => freeTwist v) hK'
      change freeTwist (freeTwist (f q)) = freeTwist (k • freeTwist (f p)) at hh
      rw [map_smul, freeTwist_involutive, freeTwist_involutive] at hh
      have ht := congrArg (fun v : Q 5 → 𝔽₃ => freeTwist v) hbNorm
      change freeTwist (a • freeTwist (g p) + d • freeTwist (g q) + e • g r) =
        freeTwist 0 at ht
      rw [map_add, map_add, map_smul, map_smul, map_smul, freeTwist_involutive,
        freeTwist_involutive, map_zero] at ht
      exact ⟨hh, hL', ht⟩
  obtain ⟨hfQ, hfR, hg⟩ := hs
  have hsites : sites (f q) = sites (f p) := by
    ext u
    simp only [mem_sites, hfQ, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right hk]
  have hSame (u : Q 5) (hu : u ∈ sites (f p)) (v : Q 5)
      (hv : v ∈ sites (g p) ∪ sites (g q)) : hammingDist u v = 4 := by
    rcases mem_union.mp hv with hv | hv
    · exact hdist p u v ((raw_sites hσ p u).mp hu) ((raw_sites hτ p v).mp hv)
    · exact hdist q u v ((raw_sites hσ q u).mp (hsites.symm ▸ hu))
        ((raw_sites hτ q v).mp hv)
  have hOther (u : Q 5) (hu : u ∈ sites (f r)) (v : Q 5)
      (hv : v ∈ sites (g r)) : hammingDist u v = 4 :=
    hdist r u v ((raw_sites hσ r u).mp hu) ((raw_sites hτ r v).mp hv)
  have hg' (v : Q 5) : a * g p v + d * g q v = -e * freeTwist (g r) v := by
    have h : a * g p v + d * g q v + e * freeTwist (g r) v = 0 := congrFun hg v
    linear_combination h
  have hpNe := raw_sites_nonempty hσ (mem_inter.mp hp).1
  have hrNe := raw_sites_nonempty hσ (mem_inter.mp hr').1
  have hbNe := raw_sites_nonempty hτ (mem_inter.mp hr').2
  rcases opposing_singleton_of_split_plane hpNe hrNe hbNe hSame hOther (neg_ne_zero.mpr he) hg'
    with h | h
  · exact impossible_singleton_of_twist hr hσ hl hfR ((raw_sites_card hσ p).symm.trans h)
  · have hh := congrArg (fun v : Q 5 → 𝔽₃ => l⁻¹ • freeTwist v) hfR
    change l⁻¹ • freeTwist (f r) = l⁻¹ • freeTwist (l • freeTwist (f p)) at hh
    rw [map_smul, freeTwist_involutive, smul_smul, inv_mul_cancel₀ hl, one_smul] at hh
    exact impossible_singleton_of_twist hr hσ (inv_ne_zero hl) hh.symm
      ((raw_sites_card hσ r).symm.trans h)

open Classical in
/-- A covering intersection of three mixed chosen banks cannot contain
two banks of one transverse parity and a third bank of the other parity. -/
theorem no_three_mixed_split {R B : Finset (Q 9)} {b : Bool} {p q r : Q 4}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements R B b 2, ¬ T ⊆ univ.map free)
    (hcover : chosenSupport R b ∪ chosenSupport B b = univ)
    (hM : chosenSupport R b ∩ chosenSupport B b = {p, q, r})
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpar : cubeParity p = cubeParity q) (hdiff : cubeParity p ≠ cubeParity r) :
    False := by
  have hthree : (chosenSupport R b ∩ chosenSupport B b).card = 3 := by
    rw [hM, card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr]
  have hrank := (mixed_restrictions b hr hb hR hB hcover hthree).2
  have hdist (s : Q 4) (u v : Q 5) (hu : lift u s ∈ bank R transverse b s)
      (hv : lift v s ∈ bank B transverse b s) : hammingDist u v = 4 :=
    cross_dist hsep hmask hu hv
  rcases hrank with ⟨hline, _⟩ | ⟨_, hline⟩
  · exact no_split_of_line hr hb hR hB hcover hM hpq hpr hqr hpar hdiff hline hdist
  · exact no_split_of_line hb hr hB hR ((union_comm _ _).trans hcover)
      ((inter_comm _ _).trans hM) hpq hpr hqr hpar hdiff
      (by rw [inter_comm (chosenSupport B b) (chosenSupport R b)]; exact hline)
      (fun s u v hu hv => (hammingDist_comm u v).trans (hdist s v u hv hu))

end Q9ThreeMixedSplitParity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
