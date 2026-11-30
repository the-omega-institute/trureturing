import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedPlaneSupports
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedCodeDuality
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeProportionalBanks

/-! Equal transverse parity makes the free twist common to three chosen
banks. An orthogonal-plane relation on their compressed eigenvectors
therefore controls the original bank supports. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThreeMixedPlaneTransfer

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport transverse lift mem_chosenSupport_iff_bankVector)
open Q9TransverseEdgeProfile (bank)
open Q9ModThreeTransverseCompression (freeTwist freeTwist_involutive twistBanks
  transverseAction bank_annihilation_iff)
open Q9ModThreeRowCovariance (huangRow)
open Q9ThreeMixedPlaneSupports (Field sites two_banks_cover_and_large_forces_singleton)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shortenedRestriction)
open Q9TransverseSelfDual (code)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private bankMod bankMod_ne_zero bankMod_annihilation twistBanks_ne_zero
  transverseAction_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private bankVector_ne_zero_iff_mem_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence

/-- The occupied chosen words of one component after projecting away
the four fixed transverse coordinates. -/
noncomputable def chosenWords (C : Finset (Q 9)) (b : Bool) (p : Q 4) : Finset (Q 5) := by
  classical
  exact univ.filter fun u => lift u p ∈ bank C transverse b p

private theorem common_twist_cancels (f : Q 4 → Field) {p q r : Q 4}
    (hpq : cubeParity p = cubeParity q) (hpr : cubeParity p = cubeParity r)
    {a d e : ZMod 3}
    (h : a • twistBanks f p + d • twistBanks f q + e • twistBanks f r = 0) :
    a • f p + d • f q + e • f r = 0 := by
  cases hp : cubeParity p
  · simpa only [twistBanks, hp, hpq.symm.trans hp, hpr.symm.trans hp,
      Bool.false_eq_true, ite_false] using h
  · apply freeTwist_involutive.injective
    simpa only [map_zero, map_add, map_smul, twistBanks, hp, hpq.symm.trans hp,
      hpr.symm.trans hp, ite_true] using h

open Classical in
/-- Each pair of occupied banks has the same union of free words when their
compressed eigenvectors satisfy a full-coordinate linear relation. An
opposing common mask of at least three words forces all three banks to
have the same singleton support. -/
private theorem geometry_of_equal_parity_row {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) {p q r : Q 4}
    (hp : p ∈ chosenSupport C b) (hq : q ∈ chosenSupport C b) (hs : r ∈ chosenSupport C b)
    (hpq : cubeParity p = cubeParity q) (hpr : cubeParity p = cubeParity r)
    {a d e : ZMod 3} (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hrow : ∀ x : Q 4 → ZMod 3, (∀ s ∉ chosenSupport C b, x s = 0) →
      (∀ s, huangRow x s = x s) → a * x p + d * x q + e * x r = 0)
    (A : Finset (Q 5))
    (hcross : ∀ u ∈ A, ∀ v ∈ chosenWords C b p ∪ chosenWords C b q,
      hammingDist u v = 4) :
    let U := chosenWords C b p ∪ chosenWords C b q
    chosenWords C b p ∪ chosenWords C b r = U ∧
    chosenWords C b q ∪ chosenWords C b r = U ∧
    (chosenWords C b p).card + (chosenWords C b q).card + (chosenWords C b r).card =
      2 * U.card + ((chosenWords C b p ∩ chosenWords C b q) ∩ chosenWords C b r).card ∧
    (3 ≤ A.card → ∃ v, chosenWords C b p = {v} ∧ chosenWords C b q = {v} ∧
      chosenWords C b r = {v}) := by
  obtain ⟨σ, hσ⟩ := hb
  let f := bankMod C σ b
  let g := twistBanks f
  have hEig : ∀ s, transverseAction g s = g s :=
    (bank_annihilation_iff f).mp (bankMod_annihilation hr hσ)
  have hzero (s : Q 4) (hn : s ∉ chosenSupport C b) : g s = 0 := by
    by_contra hz
    have hf := (twistBanks_ne_zero f s).mp hz
    apply hf
    funext v
    by_contra hv
    exact hn ((mem_chosenSupport_iff_bankVector hσ).mpr
      ⟨v, (bankMod_ne_zero hσ b s v).mp hv⟩)
  have hcompressed : a • g p + d • g q + e • g r = 0 := by
    funext u
    change a * g p u + d * g q u + e * g r u = 0
    exact hrow (fun s => g s u) (fun s h => congrFun (hzero s h) u)
      (fun s => by simpa only [huangRow, transverseAction_apply] using congrFun (hEig s) u)
  have hraw := common_twist_cancels f hpq hpr hcompressed
  have hsites (s : Q 4) : sites (f s) = chosenWords C b s := by
    ext u
    simp only [sites, chosenWords, mem_filter, mem_univ, true_and]
    exact (bankMod_ne_zero hσ b s u).trans (bankVector_ne_zero_iff_mem_bank hσ b s u)
  have hnonempty (s : Q 4) (hs : s ∈ chosenSupport C b) : (sites (f s)).Nonempty := by
    obtain ⟨v, hv⟩ := (mem_chosenSupport_iff_bankVector hσ).mp hs
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, (bankMod_ne_zero hσ b s v).mpr hv⟩⟩
  have hdist : ∀ u ∈ A, ∀ v ∈ sites (f p) ∪ sites (f q), hammingDist u v = 4 := by
    simpa only [hsites] using hcross
  simpa only [hsites] using
    two_banks_cover_and_large_forces_singleton ha hd he (congrFun hraw)
      (hnonempty p hp) (hnonempty q hq) (hnonempty r hs) A hdist

open Classical in
/-- A line on the three equal-parity mixed coordinates forces the other colour's
raw chosen masks to cover their union in pairs. If a common opposing mask has
at least three words at distance four, all three masks are the same singleton. -/
theorem geometry_of_mixed_line {R B : Finset (Q 9)} {b : Bool} {p q r : Q 4}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hbR : IsBalanced R) (hbB : IsBalanced B)
    (hcover : chosenSupport R b ∪ chosenSupport B b = univ)
    (hM : chosenSupport R b ∩ chosenSupport B b = {p, q, r})
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpq' : cubeParity p = cubeParity q) (hpr' : cubeParity p = cubeParity r)
    (hline : Module.finrank (ZMod 3) (shortenedRestriction code (chosenSupport R b)
      (chosenSupport R b ∩ chosenSupport B b)) = 1)
    (A : Finset (Q 5))
    (hcross : ∀ u ∈ A, ∀ v ∈ chosenWords B b p ∪ chosenWords B b q,
      hammingDist u v = 4) :
    let U := chosenWords B b p ∪ chosenWords B b q
    chosenWords B b p ∪ chosenWords B b r = U ∧
    chosenWords B b q ∪ chosenWords B b r = U ∧
    (chosenWords B b p).card + (chosenWords B b q).card + (chosenWords B b r).card =
      2 * U.card + ((chosenWords B b p ∩ chosenWords B b q) ∩ chosenWords B b r).card ∧
    (3 ≤ A.card → ∃ v, chosenWords B b p = {v} ∧ chosenWords B b q = {v} ∧
      chosenWords B b r = {v}) := by
  obtain ⟨a, d, e, ha, hd, he, hrow⟩ :=
    Q9ThreeMixedCodeDuality.nonzero_row_of_mixed_line hr hbR hcover hM hpq hpr hqr hline
  have hp : p ∈ chosenSupport R b ∩ chosenSupport B b := by rw [hM]; simp
  have hq : q ∈ chosenSupport R b ∩ chosenSupport B b := by rw [hM]; simp
  have hsr : r ∈ chosenSupport R b ∩ chosenSupport B b := by rw [hM]; simp
  exact geometry_of_equal_parity_row hs hbB (mem_inter.mp hp).2 (mem_inter.mp hq).2
    (mem_inter.mp hsr).2 hpq' hpr' ha hd he hrow A hcross

#print axioms geometry_of_mixed_line

end Q9ThreeMixedPlaneTransfer
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
