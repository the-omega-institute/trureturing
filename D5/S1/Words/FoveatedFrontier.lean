/- GID: D5/S1/Words/FoveatedFrontier
   generality: G
   mirror-B: D5/B/S1/Words/FoveatedFrontier
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A focused path leaves a linear frontier and XOR re-centering bijects peripheral complements. -/

import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

namespace D5.S1.Words.FoveatedFrontier

/-- The frontier of a single focus path retains its siblings and the final focal leaf. -/
abbrev Frontier {q K : Nat} (focus : Fin K → Fin (q + 1)) :=
  (Σ d : Fin K, {c : Fin (q + 1) // c ≠ focus d}) ⊕ Unit

/-- At every depth the ignored siblings give one copy of the reduced alphabet. -/
theorem frontier_card {q K : Nat} (focus : Fin K → Fin (q + 1)) :
    Fintype.card (Frontier focus) = q * K + 1 ∧
      Fintype.card (Fin K → Fin (q + 1)) = (q + 1) ^ K := by
  have h (d : Fin K) : Fintype.card {c : Fin (q + 1) // c ≠ focus d} = q := by
    exact (Fintype.card_congr (finSuccAboveEquiv (focus d)).symm).trans (Fintype.card_fin q)
  constructor
  · simp [Frontier, h, Nat.mul_comm]
  · simp

/-- XOR re-centering is its own inverse. -/
def recenter {n : Nat} (source aperture : BitVec n) : BitVec n ≃ BitVec n where
  toFun w := w ^^^ (source ^^^ aperture)
  invFun w := w ^^^ (source ^^^ aperture)
  left_inv w := by simp [BitVec.xor_assoc]
  right_inv w := by simp [BitVec.xor_assoc]

theorem recenter_focus {n : Nat} (source aperture : BitVec n) :
    recenter source aperture source = aperture := by
  change source ^^^ (source ^^^ aperture) = aperture
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Re-centering identifies the two peripheral complements exactly. -/
def recenterPeripheral {n : Nat} (source aperture : BitVec n) :
    {w : BitVec n // w ≠ source} ≃ {w : BitVec n // w ≠ aperture} :=
  Equiv.subtypeEquiv (recenter source aperture) fun w => by
    have h : recenter source aperture w = recenter source aperture source ↔ w = source :=
      (recenter source aperture).injective.eq_iff
    simpa only [recenter_focus] using (not_congr h).symm


end D5.S1.Words.FoveatedFrontier
