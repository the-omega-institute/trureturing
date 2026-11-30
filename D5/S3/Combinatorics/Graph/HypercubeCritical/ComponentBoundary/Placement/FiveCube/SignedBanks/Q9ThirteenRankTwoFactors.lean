/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenRankTwoFactors
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-rank-two-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compressed Huang rows factor the red modes and synchronize the mixed blue banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenRankTwoCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Normalization

/-! The two red modes and the common blue mixed-bank support for Cases 33 and 51. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThirteenRankTwoCapacity

open Finset
open BalancedCriticalSpectrum (Q IsSwitching)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport lift transverse)
open Q9IsotropicHuang (flipSign)
open Q9ModThreeRowCovariance (huangRow)
open Q9ModThreeTransverseCompression (twistBanks freeTwist freeTwist_involutive)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ThirteenCase43Factors (chosenField chosenField_ne_zero)
open Q9TransverseEdgeProfile (bank)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private row compressed_rows from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Factors

local notation "𝔽₃" => ZMod 3

def redSupport (l : Layout) : Finset Mask := ((redRows l).map Prod.fst).toFinset

def blueSupport (l : Layout) : Finset Mask :=
  univ.filter fun p => p.val ∈ blueMasks l

def mixedSupport (l : Layout) : Finset Mask :=
  univ.filter fun p => p.val ∈ mixedMasks l

def secondBank : Layout → Mask
  | .case33 => 12
  | .case51 => 6

/-- Change from the true-prefix to the repository's false-prefix sign. -/
def transverseSign (p : Mask) : 𝔽₃ :=
  if p.val.testBit 1 != p.val.testBit 3 then -1 else 1

private def signedRow : Layout → Mask → 𝔽₃ × 𝔽₃
  | .case33 => ![(2, 1), (0, 0), (0, 0), (2, 2), (0, 0), (1, 0), (0, 0), (0, 0), (1, 2), (0, 0), (0, 2), (1, 1), (0, 2), (2, 0), (0, 0), (0, 1)]
  | .case51 => ![(2, 2), (0, 0), (0, 0), (2, 1), (0, 0), (1, 0), (0, 2), (0, 0), (1, 1), (0, 0), (0, 0), (1, 2), (0, 0), (2, 0), (0, 1), (0, 0)]

def signedMode (l : Layout) (x y : 𝔽₃) (p : Mask) : 𝔽₃ :=
  rowValue (signedRow l p) (x, y)

theorem signedMode_eq_entry (l : Layout) (p : Mask) (r : 𝔽₃ × 𝔽₃)
    (h : (p, r) ∈ redRows l) (x y : 𝔽₃) :
    signedMode l x y p = transverseSign p * rowValue r (x, y) := by
  have hcoeff : ∀ p r, (p, r) ∈ redRows l →
      signedRow l p = (transverseSign p * r.1, transverseSign p * r.2) := by
    cases l <;> decide +kernel
  simp only [signedMode, hcoeff p r h, rowValue]
  ring

private def entry (p q : Mask) : 𝔽₃ :=
  (∑ i : Fin 4, if maskFlip p i = q then (flipSign i (cubeMask p) : 𝔽₃) else 0) -
    (if p = q then 1 else 0)

-- Each coefficient vector is a linear combination of the sixteen residual rows.
private def redWeight : Layout → Mask → Mask → 𝔽₃
  | .case33 => ![
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]]
  | .case51 => ![
      ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def blueSign (l : Layout) (p : Mask) : 𝔽₃ :=
  if p = 0 ∨ (l = .case51 ∧ p = 3) then 1 else -1

private def blueWeight (l : Layout) (p : Mask) : Mask → 𝔽₃ :=
  match l with
  | .case33 => if p = 3 then ![2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    else if p = 12 then ![2, 0, 1, 0, 1, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] else 0
  | .case51 => if p = 3 then ![1, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    else if p = 5 then ![2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] else 0

private theorem defect_zero (a : Q 4 → 𝔽₃)
    (he : ∀ q, huangRow a q = a q) (p : Mask) :
    (∑ q : Mask, entry p q * a (cubeMask q)) = 0 := by
  classical
  have h₁ (i : Fin 4) :
      (∑ q : Mask, (if maskFlip p i = q then (flipSign i (cubeMask p) : 𝔽₃) else 0) *
        a (cubeMask q)) = (flipSign i (cubeMask p) : 𝔽₃) * a (cubeMask (maskFlip p i)) := by
    simp [ite_mul]
  have h₂ : (∑ q : Mask, (if p = q then (1 : 𝔽₃) else 0) * a (cubeMask q)) =
      a (cubeMask p) := by
    simp [ite_mul]
  simp only [entry, sub_mul, sum_sub_distrib, sum_mul]
  rw [sum_comm, h₂]
  simp_rw [h₁]
  rw [Fin.sum_univ_four]
  exact sub_eq_zero.mpr (row a he p)

private theorem combination (a : Q 4 → 𝔽₃) {S : Finset Mask} (w target : Mask → 𝔽₃)
    (hz : ∀ p ∉ S, a (cubeMask p) = 0) (he : ∀ q, huangRow a q = a q)
    (hw : ∀ q ∈ S, (∑ p, w p * entry p q) = target q) :
    (∑ q : Mask, target q * a (cubeMask q)) = 0 := by
  calc
    (∑ q : Mask, target q * a (cubeMask q)) =
        ∑ q : Mask, (∑ p : Mask, w p * entry p q) * a (cubeMask q) := by
      apply sum_congr rfl
      intro q _
      by_cases hq : q ∈ S
      · rw [hw q hq]
      · rw [hz q hq, mul_zero, mul_zero]
    _ = ∑ p : Mask, w p * (∑ q : Mask, entry p q * a (cubeMask q)) := by
      simp only [sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ = 0 := by simp [defect_zero a he]

private theorem red_identity (l : Layout) :
    ∀ p q, q ∈ redSupport l → (∑ r, redWeight l p r * entry r q) =
      (if p = q then 1 else 0) - (if q = 5 then (signedRow l p).1 else 0) +
      (if q = secondBank l then (signedRow l p).2 else 0) := by
  cases l <;> decide +kernel

private theorem blue_identity (l : Layout) :
    ∀ p ∈ mixedSupport l, ∀ q ∈ blueSupport l,
      (∑ r, blueWeight l p r * entry r q) =
        (if p = q then 1 else 0) - (if q = 0 then blueSign l p else 0) := by
  cases l <;> decide +kernel

theorem red_factor (l : Layout) {a : Q 4 → 𝔽₃}
    (hz : ∀ p ∉ redSupport l, a (cubeMask p) = 0) (he : ∀ q, huangRow a q = a q)
    (p : Mask) :
    a (cubeMask p) = signedMode l (a (cubeMask 5)) (-a (cubeMask (secondBank l))) p := by
  classical
  have h := combination a (redWeight l p) (fun q =>
    (if p = q then 1 else 0) - (if q = 5 then (signedRow l p).1 else 0) +
      (if q = secondBank l then (signedRow l p).2 else 0)) hz he (red_identity l p)
  simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul,
    zero_mul, one_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true] at h
  unfold signedMode rowValue
  linear_combination h

theorem blue_factor (l : Layout) {a : Q 4 → 𝔽₃}
    (hz : ∀ p ∉ blueSupport l, a (cubeMask p) = 0) (he : ∀ q, huangRow a q = a q)
    (p : Mask) (hp : p ∈ mixedSupport l) : a (cubeMask p) = blueSign l p * a (cubeMask 0) := by
  classical
  have h := combination a (blueWeight l p) (fun q =>
    (if p = q then 1 else 0) - (if q = 0 then blueSign l p else 0))
    hz he (blue_identity l p hp)
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true] at h
  exact sub_eq_zero.mp h

private theorem parameter_even (l : Layout) :
    cubeParity (cubeMask 5) = false ∧ cubeParity (cubeMask (secondBank l)) = false := by
  cases l <;> decide +kernel

theorem mixed_even (l : Layout) : ∀ p ∈ mixedSupport l, cubeParity (cubeMask p) = false := by
  cases l <;> decide +kernel

open Classical in
theorem blue_sync (l : Layout) {B : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hr : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching B σ) (hB : chosenSupport B false = (blueSupport l).map cubeMask.toEmbedding) :
    ∀ p ∈ mixedSupport l, ∀ u : Q 5,
      lift u (cubeMask p) ∈ bank B transverse false (cubeMask p) ↔
      lift u (cubeMask 0) ∈ bank B transverse false (cubeMask 0) := by
  intro p hp u
  obtain ⟨hz, he⟩ := compressed_rows hr hs hB u
  have hh := blue_factor l hz he p hp
  have hz0 : cubeParity (cubeMask 0) = false := by decide
  simp only [twistBanks, mixed_even l p hp, hz0, Bool.false_eq_true, ite_false] at hh
  have hsign : blueSign l p ≠ 0 := by unfold blueSign; split <;> decide
  rw [← chosenField_ne_zero hs, ← chosenField_ne_zero hs, hh, mul_ne_zero_iff]
  simp [hsign]

open Classical in
theorem red_chosen_fields (l : Layout) {R : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching R σ) (hR : chosenSupport R false = (redSupport l).map cubeMask.toEmbedding) :
    let x := chosenField R σ (cubeMask 5)
    let y := fun u => -chosenField R σ (cubeMask (secondBank l)) u
    ∀ p : Mask, chosenField R σ (cubeMask p) =
      if cubeParity (cubeMask p) then freeTwist (fun u => signedMode l (x u) (y u) p)
      else fun u => signedMode l (x u) (y u) p := by
  dsimp
  intro p
  let a := chosenField R σ
  have h : twistBanks a (cubeMask p) =
      fun u => signedMode l (a (cubeMask 5) u) (-a (cubeMask (secondBank l)) u) p := by
    funext u
    obtain ⟨hz, he⟩ := compressed_rows hr hs hR u
    have h' := red_factor l hz he p
    simpa only [twistBanks, (parameter_even l).1, (parameter_even l).2,
      Bool.false_eq_true, ite_false] using h'
  cases hp : cubeParity (cubeMask p) with
  | false =>
    simpa only [a, twistBanks, hp, Bool.false_eq_true, ite_false] using h
  | true =>
    have hi := congrArg freeTwist h
    simp only [twistBanks, hp, ite_true] at hi ⊢
    rw [freeTwist_involutive (a (cubeMask p))] at hi
    exact hi

end Q9ThirteenRankTwoCapacity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
