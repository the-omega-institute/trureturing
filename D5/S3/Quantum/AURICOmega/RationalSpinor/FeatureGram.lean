/- GID: D5/S3/Quantum/AURICOmega/RationalSpinor/FeatureGram
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalSpinor/FeatureGram
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The signed fidelity of rational unit quaternions is half a dot product of five rational coordinates, so its Gram energies are half a sum of five squares and nonnegative, and it is a dot product of six rational coordinates that two-sided multiplication preserves. -/

module
prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalSpinorFeatureSix

/-! Gram energies of the signed fidelity of rational unit quaternions, and rational coordinates
that turn this fidelity into a dot product.

The theorems apply proofs from `Omega.LagrangeSchur.RationalSpinorGram` and
`Omega.LagrangeSchur.RationalSpinorFeatureSix` of OmegaMath. A `PythSpinor` is an integer
quaternion `num` with a positive integer `radius` whose square is the squared norm of `num`. It
represents the unit quaternion `num / radius` and need not be in lowest terms.
-/

namespace D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram

open Omega
open Omega.LagrangeSchur.RationalSpinorGram (kernel squareCertificate)
open Omega.LagrangeSchur.RationalSpinorFeatureSix (Feature6 feature6 dot6 act6)

/-- Let `(w, x, y, z)` be the coordinates of the unit quaternion `num / radius`. The signed fidelity
of `p` and `q` is `kernel p q`, half of one plus the dot product of their coordinates. For rational
weights `c`, the sum of `c i * c j * kernel (p i) (p j)` over `i, j < n` is
`squareCertificate p c n`, half of `(∑ c)² + (∑ c w)² + (∑ c x)² + (∑ c y)² + (∑ c z)²`. The
spinors may repeat and the weights may have any sign. -/
public theorem kappa_spin_five_squares :
    Omega.And
      (∀ p q : PythSpinor,
        IntRatio.Equivalent (kernel p q).toRatio (PythSpinor.kappa_spin p q))
      (∀ (p : Omega.Nat → PythSpinor) (c : Omega.Nat → FiniteRatio) (n : Omega.Nat),
        (Omega.LagrangeSchur.RationalFiniteGramEnergy.energy c
          (fun i j => kernel (p i) (p j)) n).Equivalent (squareCertificate p c n)) :=
  Omega.And.intro
    (fun p q => Omega.LagrangeSchur.RationalSpinorGram.kernel_toRatio p q)
    (fun p c n => Omega.LagrangeSchur.RationalSpinorGram.energy_squares p c n)

/-- Every finite quadratic form of the signed fidelity
`kappa_spin p q = (1 + ⟨p, q⟩) / 2` is nonnegative. The first `n` terms of the sequences are used.
The spinors may repeat and the finite rational weights may have any sign. -/
public theorem kappa_spin_gram_nonnegative (p : Omega.Nat → PythSpinor)
    (w : Omega.Nat → FiniteRatio) (n : Omega.Nat) :
    IntRatio.Le (IntRatio.ofInt Omega.Int.zero)
      (sumRange (IntRatio.ofInt Omega.Int.zero) IntRatio.add (fun i =>
        sumRange (IntRatio.ofInt Omega.Int.zero) IntRatio.add (fun j =>
          ((w i).toRatio.mul (w j).toRatio).mul (PythSpinor.kappa_spin (p i) (p j))) n) n) :=
  Omega.LagrangeSchur.RationalSpinorGram.kappa_spin_gram_nonnegative p w n

/-- The dot product of the six rational coordinates `1/2, 1/2, (w + x)/2, (w - x)/2, (y + z)/2,
(y - z)/2` of two rational unit quaternions is their signed fidelity. -/
public theorem feature_dot_eq_kappa_spin (p q : PythSpinor) :
    IntRatio.Equivalent (dot6 (feature6 p) (feature6 q)).toRatio (PythSpinor.kappa_spin p q) :=
  Omega.LagrangeSchur.RationalSpinorFeatureSix.dot6_feature_toRatio p q

/-- For rational unit quaternions `a` and `b`, the operation `act6 a b` on six coordinates sends
the coordinates of `p` to those of `a p b̄`, and it preserves the dot product of any two
six-coordinate vectors, including those that are not coordinates of a quaternion. -/
public theorem bilateral_action_preserves_dot (a b : PythSpinor) :
    Omega.And
      (∀ p : PythSpinor,
        (act6 a b (feature6 p)).Equivalent (feature6 ((a.mul p).mul b.conj)))
      (∀ u v : Feature6, (dot6 (act6 a b u) (act6 a b v)).Equivalent (dot6 u v)) :=
  Omega.And.intro
    (fun p => Omega.LagrangeSchur.RationalSpinorFeatureSix.act6_feature6 a b p)
    (fun u v => Omega.LagrangeSchur.RationalSpinorFeatureSix.dot6_act6 a b u v)

end D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram
