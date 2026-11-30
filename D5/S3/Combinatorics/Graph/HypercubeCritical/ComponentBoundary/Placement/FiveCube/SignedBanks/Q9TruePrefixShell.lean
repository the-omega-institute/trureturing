import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SignedShellRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixComplementPlanes

/-! Changing the prefix convention transports both the selected amplitudes
and the ambient signed rows by the same vertex signs. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9TruePrefixShell

open Finset
open BalancedCriticalSpectrum (Q flip IsSwitching switchingVector)
open BalancedCubeComponentBoundary (directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9AffineFiveShell (centre validRow)
open Q9ChosenBankTransport (lift bankVector)
open Q9CycleShellCapacity (Label shellCoeff freeRow)
open Q9IsotropicHuang (parity flipSign)
open Q9SignedShellRows (centred_row_valid)
open Q9SixComplementPlanes (gauge)

set_option linter.style.longLine false
open private fromSignedReal from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private bankMod from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private freeWord rowSign from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9RankOneAnchoredShell
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
set_option linter.style.longLine true

local notation "𝔽₃" => ZMod 3

private def vertexSign (x : Q 9) : ℤ :=
  (if x 1 = x 3 then 1 else -1) * (if x 5 = x 7 then 1 else -1)

private def trueFlip (i : Fin 9) (x : Q 9) : ℤ :=
  if i.val % 2 = 0 then flipSign i x else -flipSign i x

private theorem vertexSign_unit : ∀ x, vertexSign x = 1 ∨ vertexSign x = -1 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- Check that both prefix conventions agree after switching on all cube edges.
private theorem gauge_edge : ∀ (x : Q 9) (i : Fin 9),
    trueFlip i x * vertexSign (flip x i) = vertexSign x * flipSign i x := by
  decide +kernel

private theorem signed_centre : ∀ a : 𝔽₃, centre (-a) = -centre a := by
  decide +kernel

private theorem gauge_centre (x : Q 9) (a : 𝔽₃) :
    centre ((vertexSign x : 𝔽₃) * a) = vertexSign x * centre a := by
  rcases vertexSign_unit x with hp | hn
  · simp [hp]
  · simp [hn, signed_centre]

/-- Selected ternary amplitudes expressed in the true-prefix convention. -/
noncomputable def selectedAmplitude (C : Finset (Q 9)) (σ : Q 9 → ℝ) (x : Q 9) : 𝔽₃ :=
  if parity x = false then (vertexSign x : 𝔽₃) * fromSignedReal (switchingVector C σ x)
  else 0

open Classical in
/-- Every opposite row of the true-prefix amplitudes obeys the local integer
condition used in the shell calculation. -/
theorem true_row_valid {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (x : Q 9) (hx : parity x = true) :
    validRow (∑ i : Fin 9, trueFlip i x * centre (selectedAmplitude C σ (flip x i)))
      (directions C x).card := by
  have hrow (i : Fin 9) :
      trueFlip i x * centre (selectedAmplitude C σ (flip x i)) =
        vertexSign x * (flipSign i x *
          centre (fromSignedReal (switchingVector C σ (flip x i)) : 𝔽₃)) := by
    have hp : parity (flip x i) = false := by rw [parity_flip, hx]; rfl
    rw [selectedAmplitude, ite_eq_left hp, gauge_centre, ← mul_assoc, gauge_edge, mul_assoc]
  simp_rw [hrow]
  rw [← mul_sum]
  have h := centred_row_valid hr hs x
  rcases vertexSign_unit x with hp | hn
  · simpa only [hp, one_mul] using h
  · unfold validRow at h ⊢
    simpa only [hn, neg_one_mul, neg_eq_zero, Int.natAbs_neg] using h

private theorem gauge_lift : ∀ (p : Q 4) (u : Fin 32),
    (vertexSign (lift (freeWord u) p) : 𝔽₃) =
      gauge p * (if cubeParity p then -rowSign (freeWord u) else rowSign (freeWord u)) := by
  decide +kernel

/-- The exact shell labels give the selected graph amplitudes after the
transverse gauge is applied. -/
theorem selectedAmplitude_eq_label {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    {labels : Q 4 → Label}
    (hlabel : ∀ (p : Q 4) (u : Fin 32),
      (if cubeParity p then (freeRow (labels p).val u.val : 𝔽₃)
        else (shellCoeff (labels p).val u.val : 𝔽₃)) =
      (if cubeParity p then -rowSign (freeWord u) else rowSign (freeWord u)) *
        bankMod C σ false p (freeWord u))
    (p : Q 4) (u : Fin 32) (hp : parity (lift (freeWord u) p) = false) :
    selectedAmplitude C σ (lift (freeWord u) p) =
      gauge p * (if cubeParity p then (freeRow (labels p).val u.val : 𝔽₃)
        else (shellCoeff (labels p).val u.val : 𝔽₃)) := by
  rw [selectedAmplitude, ite_eq_left hp, gauge_lift, hlabel, mul_assoc]
  congr 1
  rw [bankMod, bankVector, ite_eq_left hp]

#print axioms true_row_valid
#print axioms selectedAmplitude_eq_label

end Q9TruePrefixShell
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
