/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9OppositeMixedExclusion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9OppositeMixedExclusion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two mixed chosen banks have the same transverse parity. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CoherentFreeShell
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedShell

/-! Opposite transverse parities force a signed shell that violates real
exterior cancellation. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9OppositeMixedExclusion

open Finset
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching flip_adj)
open BalancedCubeComponentBoundary (flip_injective)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (flipSign)
open Q9ChosenBankTransport (lift transverse chosenSupport bankVector)
open Q9TransverseEdgeProfile (bank)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9ModThreeTransverseCompression (freeTwist freeSignAction)
open Q9OppositeMixedTwist (opposite_bank_twist)
open Q9OppositeMixedShell (opposite_mixed_counts)
open Q9CoherentFreeShell (no_coherent_shell)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
open private flipSign_flip_of_le from
  D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.HuangLastCoordinateFold
open private freeAction_apply freeSignAction_apply freeSignAction_square bankMod bankMod_ne_zero
  from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private unitOrZero_bank fromSignedReal fromSignedReal_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private bank_card_eq_free_words bankVector_ne_zero_iff_mem_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity

local notation "𝔽₃" => ZMod 3
local notation "flip" => BalancedCriticalSpectrum.flip

private theorem flipSign_unit (u : Q 5) (i : Fin 5) : flipSign i u = 1 ∨ flipSign i u = -1 := by
  apply sq_eq_one_iff.mp
  apply Int.cast_injective (α := ℝ)
  simpa only [Int.cast_pow, flipSign_cast, Int.cast_one] using
    SupportedEigenSaturation.matrix_sq_of_adj (flip_adj u i)

open Classical in
private theorem coherent_twist {f : Q 5 → 𝔽₃} {u : Q 5}
    (hf : (univ.filter fun v => f v ≠ 0) = {u}) (i : Fin 5) :
    (flipSign i u : 𝔽₃) * freeTwist f (flip u i) = freeSignAction f u := by
  rw [freeTwist, Module.End.mul_apply, freeAction_apply, sum_eq_single i]
  · rw [BalancedCriticalSpectrum.flip_flip, flipSign_flip_of_le i i le_rfl u, ← mul_assoc]
    rcases flipSign_unit u i with h | h <;> norm_num [h]
  · intro j _ hji
    have hne : flip (flip u i) j ≠ u := by
      intro h
      apply hji
      apply flip_injective (flip u i)
      exact h.trans (BalancedCriticalSpectrum.flip_flip u i).symm
    have hz : f (flip (flip u i) j) = 0 := by
      by_contra h
      apply hne
      have hm : flip (flip u i) j ∈ univ.filter (fun v => f v ≠ 0) :=
        mem_filter.mpr ⟨mem_univ _, h⟩
      exact mem_singleton.mp (hf ▸ hm)
    simp only [freeSignAction_apply, hz, mul_zero]
  · intro h
    exact (h (mem_univ i)).elim

open Classical in
private theorem impossible_singleton_of_twist {C : Finset (Q 9)} {b : Bool} {p q : Q 4}
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    {σ : Q 9 → ℝ} (hs : IsSwitching C σ)
    {a : 𝔽₃} (ha : a ≠ 0) (he : bankMod C σ b q = a • freeTwist (bankMod C σ b p))
    (h1 : (bank C transverse b p).card = 1) : False := by
  let f := bankMod C σ b p
  have hmem (v : Q 5) : f v ≠ 0 ↔ lift v p ∈ bank C transverse b p :=
    (bankMod_ne_zero hs b p v).trans (bankVector_ne_zero_iff_mem_bank hs b p v)
  have hcard : (univ.filter fun v => f v ≠ 0).card = 1 := by
    rw [← h1, bank_card_eq_free_words]
    simp only [hmem]
  obtain ⟨u, hu⟩ := card_eq_one.mp hcard
  have hm : u ∈ univ.filter (fun v => f v ≠ 0) := hu.symm ▸ mem_singleton_self u
  have hfu : f u ≠ 0 := (mem_filter.mp hm).2
  have hsign : freeSignAction f u ≠ 0 := by
    intro hz
    have h := congrFun (freeSignAction_square f) u
    rw [freeSignAction_apply (freeSignAction f) u, hz, mul_zero] at h
    exact hfu h.symm
  let c := a * freeSignAction f u
  have hc : c ≠ 0 := mul_ne_zero ha hsign
  let w (i : Fin 5) : ℤ := flipSign i u * fromSignedReal (bankVector C σ b q (flip u i))
  have hw (i : Fin 5) : (w i : 𝔽₃) = c := by
    simp only [w, Int.cast_mul]
    change (flipSign i u : 𝔽₃) * bankMod C σ b q (flip u i) = c
    have hv : bankMod C σ b q (flip u i) = a * freeTwist f (flip u i) := congrFun he (flip u i)
    rw [hv, ← mul_assoc, mul_comm (a := (flipSign i u : 𝔽₃)) (b := a),
      mul_assoc, coherent_twist hu i]
  have hwUnit (i : Fin 5) : w i = 1 ∨ w i = -1 := by
    rcases unitOrZero_bank hs b q (flip u i) with hz | hp | hn
    · have h : w i = 0 := by simp [w, hz, fromSignedReal]
      exact False.elim (hc (by simpa only [h, Int.cast_zero] using (hw i).symm))
    · rcases flipSign_unit u i with ht | ht <;> norm_num [w, hp, ht, fromSignedReal]
    · rcases flipSign_unit u i with ht | ht <;> norm_num [w, hn, ht, fromSignedReal]
  have hEqual (i : Fin 5) : w i = w 0 := by
    have h := (hw i).trans (hw 0).symm
    have hne : (1 : 𝔽₃) ≠ -1 := by decide
    rcases hwUnit i with hi | hi <;> rcases hwUnit 0 with h0 | h0
    · exact hi.trans h0.symm
    · exact False.elim (hne (by simpa only [hi, h0, Int.cast_one, Int.cast_neg] using h))
    · exact False.elim (hne (by simpa only [hi, h0, Int.cast_one, Int.cast_neg] using h.symm))
    · exact hi.trans h0.symm
  have hCast (i : Fin 5) : (w i : ℝ) =
      (flipSign i u : ℝ) * bankVector C σ b q (flip u i) := by
    simp only [w, Int.cast_mul, fromSignedReal_cast (unitOrZero_bank hs _ _ _)]
  have hAbs : |(w 0 : ℝ)| = 1 := by
    rcases hwUnit 0 with h | h <;> norm_num [h]
  exact no_coherent_shell hrC hs u q hAbs
    (fun i => (hCast i).symm.trans (congrArg (fun n : ℤ => (n : ℝ)) (hEqual i)))

open Classical in
private theorem impossible_singleton {C D : Finset (Q 9)} {b : Bool} {p q : Q 4}
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hpar : cubeParity p ≠ cubeParity q)
    (hST : chosenSupport C b ∩ chosenSupport D b = {p, q})
    (h1 : (bank C transverse b p).card = 1) : False := by
  obtain ⟨σ, hs⟩ := hbC
  have hST' : chosenSupport C b ∩ chosenSupport D b = {q, p} := by
    simpa only [pair_comm] using hST
  obtain ⟨a, ha, he⟩ := opposite_bank_twist hrC hrD hs hbD hpar.symm hST'
  exact impossible_singleton_of_twist hrC hs ha he h1

open Classical in
/-- Exactly two mixed banks in the five-free-axis branch must have the same
transverse parity. -/
theorem no_opposite_mixed {C D : Finset (Q 9)} {b : Bool} {p q : Q 4}
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (hpar : cubeParity p ≠ cubeParity q)
    (hST : chosenSupport C b ∩ chosenSupport D b = {p, q}) : False := by
  have h := opposite_mixed_counts hrC hrD hbC hbD hsep hmask hpar hST
  rcases h with h | h
  · exact impossible_singleton hrC hrD hbC hbD hpar hST h.1
  · exact impossible_singleton hrD hrC hbD hbC hpar ((inter_comm _ _).trans hST) h.2.1

end Q9OppositeMixedExclusion
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
