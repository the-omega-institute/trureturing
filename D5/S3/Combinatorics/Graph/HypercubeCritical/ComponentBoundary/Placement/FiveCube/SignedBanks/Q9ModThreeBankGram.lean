/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ModThreeBankGram
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The free-bank involution negates the Gram form and transfers quadratic identities to bank counts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.HuangLastCoordinateFold

/-! The free-coordinate involution multiplies a bank's Gram pairing by minus
one. Quadratic identities on the supported transverse eigenspace therefore
give exact congruences on the chosen bank occupation counts. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ModThreeTransverseCompression

open Finset
open scoped BigOperators Classical
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching)
local notation "flip" => BalancedCriticalSpectrum.flip
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (flipSign)
open Q9ChosenBankTransport (transverse chosenSupport lift bankVector mem_chosenSupport_iff_bankVector)
open Q9TransverseEdgeProfile (bank)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private flipSign_flip_of_le from
  D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.HuangLastCoordinateFold
open private freeSignInt freeSignInt_cast freeSign_sq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private freeAction_apply freeSignAction_apply freeAction_square bankMod bankMod_ne_zero
  bankMod_annihilation twistBanks_ne_zero transverseAction_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private bankVector_ne_zero_iff_mem_bank bank_card_eq_free_words from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence

local notation "𝔽₃" => ZMod 3
local notation "V" => (Q 5 → 𝔽₃)

private def gram (f g : V) : 𝔽₃ := ∑ u, f u * g u

private theorem freeAction_adjoint (f g : V) : gram (freeAction f) g = gram f (freeAction g) := by
  simp only [gram, freeAction_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Q 5)))]
  apply sum_congr rfl
  intro i _
  let E : Q 5 ≃ Q 5 := ⟨fun x => flip x i, fun x => flip x i,
    fun x => BalancedCriticalSpectrum.flip_flip x i, fun x => BalancedCriticalSpectrum.flip_flip x i⟩
  calc
    _ = ∑ u : Q 5, (flipSign i (E u) : 𝔽₃) * f (flip (E u) i) * g (E u) :=
      (Equiv.sum_comp E (fun u => (flipSign i u : 𝔽₃) * f (flip u i) * g u)).symm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      have hsign := flipSign_flip_of_le i i le_rfl u
      change (flipSign i (flip u i) : 𝔽₃) * f (flip (flip u i) i) * g (flip u i) = _
      rw [hsign]
      simp only [BalancedCriticalSpectrum.flip_flip]
      ring

private theorem freeSignAction_gram (f g : V) :
    gram (freeSignAction f) (freeSignAction g) = gram f g := by
  unfold gram
  apply sum_congr rfl
  intro u _
  have hs (x : Q 5) : (freeSignInt x : 𝔽₃) ^ 2 = 1 := by
    have hi : freeSignInt x ^ 2 = 1 := by
      apply Int.cast_injective (α := ℝ)
      simpa only [Int.cast_pow, freeSignInt_cast, Int.cast_one] using freeSign_sq x
    simpa only [Int.cast_pow, Int.cast_one] using congrArg (fun z : ℤ => (z : 𝔽₃)) hi
  simp only [freeSignAction_apply]
  calc
    _ = (freeSignInt u : 𝔽₃) ^ 2 * (f u * g u) := by ring
    _ = _ := by rw [hs, one_mul]

/-- The free twist preserves its square and reverses the Gram pairing. -/
private theorem freeTwist_gram (f g : V) :
    gram (freeTwist f) (freeTwist g) = -gram f g := by
  change gram (freeAction (freeSignAction f)) (freeAction (freeSignAction g)) = _
  rw [freeAction_adjoint, freeAction_square]
  have he (u : Q 5) : freeSignAction f u * (-freeSignAction g) u =
      -(freeSignAction f u * freeSignAction g u) := by simp
  calc
    _ = -gram (freeSignAction f) (freeSignAction g) := by
      simp only [gram, he, sum_neg_distrib]
    _ = -gram f g := by rw [freeSignAction_gram]

private theorem bankMod_gram {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) (b : Bool) (p : Q 4) :
    gram (bankMod C σ b p) (bankMod C σ b p) = (bank C transverse b p).card := by
  classical
  rw [bank_card_eq_free_words]
  unfold gram
  have hc : ∀ z : 𝔽₃, z * z = if z = 0 then 0 else 1 := by decide
  simp only [hc]
  have he (u : Q 5) : bankMod C σ b p u ≠ 0 ↔ lift u p ∈ bank C transverse b p :=
    (bankMod_ne_zero hs b p u).trans (bankVector_ne_zero_iff_mem_bank hs b p u)
  simp only [← he]
  simpa only [ite_not] using
    (sum_boole (R := 𝔽₃) (fun u : Q 5 => bankMod C σ b p u ≠ 0) (univ : Finset (Q 5)))

/-- A quadratic relation valid on every scalar supported transverse eigenvector
induces a signed congruence on the actual chosen bank counts. -/
theorem chosen_bank_gram_relation {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced C)
    (w : Q 4 → 𝔽₃)
    (h : ∀ x : Q 4 → 𝔽₃, (∀ p ∉ chosenSupport C b, x p = 0) →
      (∀ p, (∑ i : Fin 4, (flipSign i p : 𝔽₃) * x (flip p i)) = x p) →
      (∑ p, w p * (x p * x p)) = 0) :
    (∑ p, w p * ((if cubeParity p then -1 else 1) * (bank C transverse b p).card)) = 0 := by
  obtain ⟨σ, hs⟩ := hb
  let f := bankMod C σ b
  let g := twistBanks f
  have he : ∀ p, transverseAction g p = g p :=
    (bank_annihilation_iff f).mp (bankMod_annihilation hr hs)
  have hzero (p : Q 4) (hp : p ∉ chosenSupport C b) : g p = 0 := by
    by_contra hn
    have hf := (twistBanks_ne_zero f p).mp hn
    apply hf
    funext u
    by_contra ha
    exact hp ((mem_chosenSupport_iff_bankVector hs).mpr ⟨u, (bankMod_ne_zero hs b p u).mp ha⟩)
  have hgram (p : Q 4) : gram (g p) (g p) =
      (if cubeParity p then -1 else 1) * (bank C transverse b p).card := by
    unfold g twistBanks
    split
    · rw [freeTwist_gram, bankMod_gram hs, neg_one_mul]
    · rw [bankMod_gram hs, one_mul]
  simp only [← hgram, gram, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro u _
  exact h (fun p => g p u) (fun p hp => congrFun (hzero p hp) u)
    (fun p => by simpa only [transverseAction_apply] using congrFun (he p) u)

#print axioms chosen_bank_gram_relation

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ModThreeTransverseCompression
