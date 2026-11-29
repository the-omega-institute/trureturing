/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SaturatedEdgeQuotient
   generality: G
   mirror-B: none(waiver:covered-by-q9-saturated-edge-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A nonconstant residual three-cube colouring has total saturation capacity at most ten. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum
import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeBitMoves

/-! The residual three-cube bound for a saturated opposite-colour pure edge. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SaturatedEdgeQuotient

open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec cubeBitVec_xor_single)

/-- The number of residual coordinate flips that preserve the slice owner. -/
def sameColourDegree (owner : Q 3 → Bool) (r : Q 3) : ℕ :=
  (Finset.univ.filter fun i : Fin 3 => owner (BalancedCriticalSpectrum.flip r i) = owner r).card

/-- The sum of the capacities at the owning and other endpoints of a slice. -/
def sliceCapacity (d : ℕ) : ℕ :=
  (if d ≤ 1 then 1 else 0) + (if d = 3 then 2 else 0)

private def cubeIndex : Fin 8 ≃ Q 3 :=
  (show Fin 8 ≃ BitVec 3 from ⟨@BitVec.ofFin 3, BitVec.toFin, fun _ => rfl, fun x => by cases x; rfl⟩).trans
    (cubeBitVec 3)

private def maskDegree (mask : BitVec 8) (r : BitVec 3) : ℕ :=
  (Finset.univ.filter fun i : Fin 3 =>
    mask.getLsbD (r ^^^ BitVec.ofNat 3 (2 ^ i.val)).toNat = mask.getLsbD r.toNat).card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask_capacity :
    ∀ bits : Fin 256,
      (∃ r : Fin 8, (@BitVec.ofFin 8 bits).getLsbD r.val = false) →
      (∃ r : Fin 8, (@BitVec.ofFin 8 bits).getLsbD r.val = true) →
      (∑ r : Fin 8, sliceCapacity (maskDegree (@BitVec.ofFin 8 bits) (@BitVec.ofFin 3 r))) ≤ 10 := by
  decide +kernel

/-- The two nonempty owner classes of a residual three-cube have total capacity at most ten. -/
theorem sum_sliceCapacity_le_ten (owner : Q 3 → Bool)
    (hfalse : ∃ r, owner r = false) (htrue : ∃ r, owner r = true) :
    (∑ r : Q 3, sliceCapacity (sameColourDegree owner r)) ≤ 10 := by
  let encode : Fin 8 → Bool := fun x => owner (cubeBitVec 3 (BitVec.ofFin x))
  let mask := (cubeBitVec 8).symm encode
  have hmask (x : BitVec 3) : mask.getLsbD x.toNat = owner (cubeBitVec 3 x) := by
    change (cubeBitVec 8 mask) x.toFin = owner (cubeBitVec 3 x)
    rw [show cubeBitVec 8 mask = encode from (cubeBitVec 8).apply_symm_apply encode]
  have hx (x : BitVec 3) : sameColourDegree owner (cubeBitVec 3 x) = maskDegree mask x := by
    unfold sameColourDegree maskDegree
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [hmask, hmask, cubeBitVec_xor_single]
    rfl
  obtain ⟨x, hx0⟩ := hfalse
  obtain ⟨y, hy1⟩ := htrue
  have h0 : ∃ r : Fin 8, mask.getLsbD r.val = false :=
    ⟨((cubeBitVec 3).symm x).toFin, by
      change mask.getLsbD ((cubeBitVec 3).symm x).toNat = false
      rw [hmask, Equiv.apply_symm_apply, hx0]⟩
  have h1 : ∃ r : Fin 8, mask.getLsbD r.val = true :=
    ⟨((cubeBitVec 3).symm y).toFin, by
      change mask.getLsbD ((cubeBitVec 3).symm y).toNat = true
      rw [hmask, Equiv.apply_symm_apply, hy1]⟩
  rw [← Equiv.sum_comp cubeIndex]
  have he (r : Fin 8) : cubeIndex r = cubeBitVec 3 (@BitVec.ofFin 3 r) := rfl
  simp only [Function.comp_apply, he, hx]
  exact mask_capacity mask.toFin h0 h1

/-- Per-slice bounds give a bound on the total opposite-parity occupancy
across the two endpoints. -/
theorem sum_opposite_le_ten {owner : Q 3 → Bool}
    (hfalse : ∃ r, owner r = false) (htrue : ∃ r, owner r = true)
    (opposite : Q 3 → ℕ)
    (hslice : ∀ r, opposite r ≤ sliceCapacity (sameColourDegree owner r)) :
    (∑ r : Q 3, opposite r) ≤ 10 := by
  calc
    (∑ r : Q 3, opposite r) ≤ ∑ r : Q 3, sliceCapacity (sameColourDegree owner r) :=
      Finset.sum_le_sum fun r _ => hslice r
    _ ≤ 10 := sum_sliceCapacity_le_ten owner hfalse htrue

/-- The joint occupancy weights the total chosen occupancy twice and the
opposite-parity occupancy once. -/
theorem joint_le_forty_two {owner : Q 3 → Bool}
    (hfalse : ∃ r, owner r = false) (htrue : ∃ r, owner r = true)
    (chosen : ℕ) (hchosen : chosen ≤ 16) (opposite : Q 3 → ℕ)
    (hslice : ∀ r, opposite r ≤ sliceCapacity (sameColourDegree owner r)) :
    2 * chosen + (∑ r : Q 3, opposite r) ≤ 42 := by
  have hopposite := sum_opposite_le_ten hfalse htrue opposite hslice
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SaturatedEdgeQuotient
