/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseOverlap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseOverlap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parity orthogonality excludes singleton overlaps and couples two shared banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeProportionalBanks
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenSupport
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseSelfDual

/-! The parity pairing restricts to the overlap of two supported transverse fields. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9TransverseOverlap

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport lift transverse)
open Q9TransverseEdgeProfile (bank)
open Q9ModThreeTransverseCompression (chosen_bank_mem_iff_of_proportional)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open Q9ModThreeRowCovariance (RowSupported huangRow rowSupported_chosenSupport)
open Q9TransverseEigenSupport (rowSupported_iff_eigen)
open Q9TransverseSelfDual (pairing paritySign paritySign_ne_zero code code_orthogonal
  mem_code pairing_eq_diagonal)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (diagonalPairing_apply)

local notation "𝔽₃" => ZMod 3

private theorem sum_inter_eq_zero {S T : Finset (Q 4)} {f g : Q 4 → 𝔽₃}
    (hfS : ∀ p ∉ S, f p = 0) (hgT : ∀ p ∉ T, g p = 0)
    (hf : ∀ p, huangRow f p = f p) (hg : ∀ p, huangRow g p = g p) :
    (∑ p ∈ S ∩ T, paritySign p * f p * g p) = 0 := by
  have hg' : g ∈ pairing.orthogonal code := code_orthogonal.symm ▸ (mem_code g).mpr hg
  have h := LinearMap.BilinForm.mem_orthogonal_iff.mp hg' f ((mem_code f).mpr hf)
  rw [show pairing f g = (∑ p, paritySign p * f p * g p) by
    rw [pairing_eq_diagonal, diagonalPairing_apply]] at h
  rw [← h]
  refine sum_subset (subset_univ _) fun p _ hp => ?_
  by_cases hs : p ∈ S
  · simp [hgT p (fun ht => hp (mem_inter.mpr ⟨hs, ht⟩))]
  · simp [hfS p hs]

/-- Two supports satisfying exterior cancellation cannot meet in just one bank. -/
theorem inter_card_ne_one {S T : Finset (Q 4)} (hS : RowSupported S) (hT : RowSupported T) :
    (S ∩ T).card ≠ 1 := by
  intro h
  obtain ⟨p, hp⟩ := card_eq_one.mp h
  have hm : p ∈ S ∩ T := hp.symm ▸ mem_singleton_self p
  obtain ⟨f, hf, hfS, hfe⟩ := (rowSupported_iff_eigen S).mp hS p (mem_inter.mp hm).1
  obtain ⟨g, hg, hgT, hge⟩ := (rowSupported_iff_eigen T).mp hT p (mem_inter.mp hm).2
  have hz := sum_inter_eq_zero hfS hgT hfe hge
  rw [hp, sum_singleton] at hz
  exact (mul_ne_zero (mul_ne_zero (paritySign_ne_zero p) hf) hg) hz

/-- If the overlap has two banks, all supported eigenvectors of the first colour
have proportional values on the overlap, with a fixed nonzero ratio. -/
theorem proportional_of_inter_pair {S T : Finset (Q 4)} {p q : Q 4}
    (hpq : p ≠ q) (hST : S ∩ T = {p, q})
    (hS : RowSupported S) (hT : RowSupported T) :
    ∃ a : 𝔽₃, a ≠ 0 ∧ ∀ f : Q 4 → 𝔽₃, (∀ r ∉ S, f r = 0) →
      (∀ r, huangRow f r = f r) → f p = a * f q := by
  have hp : p ∈ S ∩ T := hST.symm ▸ mem_insert_self p {q}
  obtain ⟨g, hg, hgT, hge⟩ := (rowSupported_iff_eigen T).mp hT p (mem_inter.mp hp).2
  let c := paritySign p * g p
  have hc : c ≠ 0 := mul_ne_zero (paritySign_ne_zero p) hg
  have heq (f : Q 4 → 𝔽₃) (hfS : ∀ r ∉ S, f r = 0) (hfe : ∀ r, huangRow f r = f r) :
      c * f p + (paritySign q * g q) * f q = 0 := by
    have hz := sum_inter_eq_zero hfS hgT hfe hge
    rw [hST, sum_insert (by simpa using hpq), sum_singleton] at hz
    linear_combination hz
  have hgq : g q ≠ 0 := by
    intro hz
    obtain ⟨f, hf, hfS, hfe⟩ := (rowSupported_iff_eigen S).mp hS p (mem_inter.mp hp).1
    exact (mul_ne_zero hc hf) (by simpa [hz] using heq f hfS hfe)
  let a := -(paritySign q * g q) / c
  refine ⟨a, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (paritySign_ne_zero q) hgq)) hc,
    fun f hfS hfe => ?_⟩
  apply mul_left_cancel₀ hc
  have hca : c * a = -(paritySign q * g q) := by
    rw [mul_comm, show a = _ from rfl, div_mul_cancel₀ _ hc]
  rw [← mul_assoc, hca]
  linear_combination heq f hfS hfe

open Classical in
/-- Any two balanced cubic colours in the five-free-axis splitting have zero or
at least two mixed chosen banks. -/
theorem no_single_mixed {C D : Finset (Q 9)} (b : Bool)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D) :
    (chosenSupport C b ∩ chosenSupport D b).card ≠ 1 :=
  inter_card_ne_one (rowSupported_chosenSupport hrC hbC) (rowSupported_chosenSupport hrD hbD)

open Classical in
/-- Shared banks of equal transverse parity carry the same chosen free words in
each colour when these are the only two mixed chosen banks. -/
theorem synchronized_chosen_banks {C D : Finset (Q 9)} {b : Bool} {p q : Q 4}
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hpq : p ≠ q) (hpar : cubeParity p = cubeParity q)
    (hST : chosenSupport C b ∩ chosenSupport D b = {p, q}) (u : Q 5) :
    (lift u p ∈ bank C transverse b p ↔ lift u q ∈ bank C transverse b q) ∧
      (lift u p ∈ bank D transverse b p ↔ lift u q ∈ bank D transverse b q) := by
  have hC := rowSupported_chosenSupport (b := b) hrC hbC
  have hD := rowSupported_chosenSupport (b := b) hrD hbD
  obtain ⟨a, ha, he⟩ := proportional_of_inter_pair hpq hST hC hD
  obtain ⟨a', ha', he'⟩ := proportional_of_inter_pair hpq
    ((inter_comm _ _).trans hST) hD hC
  exact ⟨chosen_bank_mem_iff_of_proportional hrC hbC hpar ha he u,
    chosen_bank_mem_iff_of_proportional hrD hbD hpar ha' he' u⟩

end Q9TransverseOverlap
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
