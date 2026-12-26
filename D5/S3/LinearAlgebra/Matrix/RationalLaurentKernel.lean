/- GID: D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/RationalLaurentKernel
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Range, equality case, two-sided chord bounds, and Gram energy signs with an exact negative witness, for a rational Laurent kernel. -/

module
prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyEnergyClosedFraction
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyNodeInjective
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentKernelSeparation

/-! A normalized Laurent kernel on the rational points of the unit circle.

The theorems apply proofs from `Omega.LagrangeSchur` of OmegaMath. A node is a pair of rational
coordinates `x + iy`, and it is a unit node when `x² + y² = 1`. The parameter `n` stands for the
order `k = n + 2`, so every order `k ≥ 2` occurs. With `ρ = conj(zᵢ) zⱼ`, `m = k - 1` and
`e = 1 / (4 (C(2k,k) - 1))`, the kernel is
`K(zᵢ, zⱼ) = (2m + 2e + Σ_{h=1}^{m} 2 Re ρ^h - 2e Re ρ^k) / (4m)`.
The energy of `N` nodes with rational weights `w` is `Σ_{i,j<N} wᵢ wⱼ K(zᵢ, zⱼ)`.
-/

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.RationalLaurentKernel

open Omega
open Omega.Polynomial
open Omega.LagrangeSchur
open Omega.LagrangeSchur.RationalLaurentNormalizedKernel (kernel)
open Omega.LagrangeSchur.RationalLaurentParameters (normalizationDenominator)
open Omega.LagrangeSchur.RationalLaurentKernelNormIdentities (relativeNode)
open Omega.LagrangeSchur.RationalLaurentKernelRange (powerSquareSum)
open Omega.LagrangeSchur.RationalFiniteGramEnergy (energy)
open Omega.LagrangeSchur.RationalCayleyIdentifications (node)
open Omega.LagrangeSchur.RationalCayleyLaurentWitness (weights sampleCount)

/-- At two unit nodes the kernel lies between `0` and `1`. -/
theorem kernel_bounds (n : Omega.Nat)
    (z : Omega.Nat → RatQuadPoly Omega.Int.zero Omega.Int.one.neg) (i j : Omega.Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    Omega.And (FiniteRatio.zero.Le (kernel n z i j)) ((kernel n z i j).Le FiniteRatio.one) :=
  RationalLaurentKernelRange.kernel_bounds n z i j hi hj

/-- At two unit nodes `5 · 4(k - 1) · (1 - K) - 4 |1 - conj(zᵢ) zⱼ|²` is nonnegative, that is,
`1 - K ≥ |zᵢ - zⱼ|² / (5 (k - 1))`. -/
theorem kernel_coercivity (n : Omega.Nat)
    (z : Omega.Nat → RatQuadPoly Omega.Int.zero Omega.Int.one.neg) (i j : Omega.Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    RatioNonneg
      (((FiniteRatio.ofInt (Omega.Int.ofNat Omega.Nat.zero.succ.succ.succ.succ.succ)).mul
        ((normalizationDenominator n).mul (FiniteRatio.one.sub (kernel n z i j)))).sub
        ((FiniteRatio.ofInt (Omega.Int.ofNat Omega.Nat.zero.succ.succ.succ.succ)).mul
          (QuadPoly.norm rationalRing
            (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (relativeNode z i j))))) :=
  RationalLaurentKernelSeparation.kernel_coercivity n z i j hi hj

/-- At two unit nodes `1 - K ≤ (1² + ⋯ + (k - 1)²) / (4 (k - 1)) · |1 - conj(zᵢ) zⱼ|²`. Together
with `kernel_coercivity` this bounds `1 - K` on both sides by multiples of `|zᵢ - zⱼ|²`. -/
theorem kernel_gap_upper_bound (n : Omega.Nat)
    (z : Omega.Nat → RatQuadPoly Omega.Int.zero Omega.Int.one.neg) (i j : Omega.Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    (FiniteRatio.one.sub (kernel n z i j)).Le
      (((normalizationDenominator n).inv.mul (powerSquareSum n.succ)).mul
        (QuadPoly.norm rationalRing
          (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (relativeNode z i j)))) :=
  RationalLaurentKernelRange.kernel_gap_upper_bound n z i j hi hj

/-- At two unit nodes the kernel equals `1` exactly when the nodes have equal coordinates. -/
theorem kernel_eq_one_iff (n : Omega.Nat)
    (z : Omega.Nat → RatQuadPoly Omega.Int.zero Omega.Int.one.neg) (i j : Omega.Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    Omega.Iff ((kernel n z i j).Equivalent FiniteRatio.one)
      (QuadPoly.Equivalent rationalRing (z i) (z j)) :=
  RationalLaurentKernelSeparation.kernel_eq_one_iff n z i j hi hj

/-- The energy of `N` unit nodes with rational weights of any sign is nonnegative when `N` is at
most the order `k = n + 2`. The nodes may repeat. The first hypothesis is the conjunction of the
unit conditions for the indices below `N`, and the second is `N + extra = k`. -/
theorem energy_nonnegative (w : Omega.Nat → FiniteRatio)
    (z : Omega.Nat → RatQuadPoly Omega.Int.zero Omega.Int.one.neg) (N n extra : Omega.Nat)
    (hunit : sumRange Omega.True Omega.And
      (fun i => (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) N)
    (hcount : Omega.Eq (N.add extra) n.succ.succ) :
    FiniteRatio.zero.Le (energy w (kernel n z) N) :=
  RationalLaurentNormalizedKernel.energy_nonnegative w z N n extra hunit hcount

/-- For every order `k = n + 2` the nodes `z_j = (1 + ij) / (1 - ij)` are unit nodes, and nodes with
different indices are different. With the integer weights `(-1)^j C(2k-1, j) (1 + j²)^(k-1)` the
energy of the `2k` nodes `z_0, …, z_{2k-1}` is
`-e · 2^(2s) (s!)² / (2(k - 1) ∏_{j<2k} (1 + j²))`, where `s = 2k - 1` and
`e = 1 / (4 (C(2k,k) - 1))`, and this value is negative. -/
theorem witness_energy_negative (n : Omega.Nat) :
    Omega.And (∀ j : Omega.Nat, (QuadPoly.norm rationalRing (node j)).Equivalent FiniteRatio.one)
      (Omega.And
        (∀ i j : Omega.Nat,
          Omega.Iff (QuadPoly.Equivalent rationalRing (node i) (node j)) (Omega.Eq i j))
        (Omega.And
          ((energy (weights n.succ) (kernel n node) (sampleCount n.succ)).Equivalent
            (((RationalLaurentParameters.epsilon n).mul
              (RationalCayleyHighestClosedValue.normNumerator (n.succ.add n.succ).succ)).mul
              (RationalCayleyEnergyClosedFraction.combinedDenominator n).inv).neg)
          ((energy (weights n.succ) (kernel n node) (sampleCount n.succ)).Lt FiniteRatio.zero))) :=
  .intro RationalCayleyIdentifications.node_norm_one
    (.intro RationalCayleyNodeInjective.node_equivalent_iff
      (.intro (RationalCayleyEnergyClosedFraction.normalized_energy_single_fraction n)
        (RationalLaurentNormalizedKernel.witness_energy_strictly_negative n)))

end D5.S3.LinearAlgebra.Matrix.RationalLaurentKernel
