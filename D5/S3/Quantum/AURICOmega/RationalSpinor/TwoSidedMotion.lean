/- GID: D5/S3/Quantum/AURICOmega/RationalSpinor/TwoSidedMotion
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalSpinor/TwoSidedMotion
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Two-sided multiplication by rational unit quaternions preserves the signed fidelity, and two pairs of rational unit quaternions have equal signed fidelity exactly when a two-sided multiplication by integer quaternions with square norm product carries one to the other after scaling. -/

module
prelude
public import OmegaMath.Ternion.Heap.RationalHomogeneity

/-! Two-sided multiplications and the signed fidelity of rational unit quaternions.

A `PythSpinor` is an integer quaternion `num` with a positive integer `radius` whose square is the
squared norm of `num`. It represents the unit quaternion `num / radius`. The signed fidelity of
`x` and `y` is `(1 + ⟨x, y⟩) / 2`.

The theorems apply proofs from `Omega.PythSpinor` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.RationalSpinor.TwoSidedMotion

open Omega

/-- For rational unit quaternions `p` and `q`, the map `x ↦ p x q` preserves the signed fidelity.
The factor `q` may be the conjugate of a rational unit quaternion. -/
theorem kappa_spin_two_sided_invariant (p q x y : PythSpinor) :
    IntRatio.Equivalent
      (PythSpinor.kappa_spin ((p.mul x).mul q) ((p.mul y).mul q))
      (PythSpinor.kappa_spin x y) :=
  PythSpinor.kappa_spin_mul_mul p q x y

/-- Let `x`, `y`, `x'` and `y'` be rational unit quaternions. The signed fidelity of `x` and `y`
equals that of `x'` and `y'` exactly when there are integer quaternions `p` and `q` and a nonzero
integer `c` with `|p|² |q|² = c²` such that `p x q / c = x'` and `p y q / c = y'`. The equations are
stated for the integer numerators. The product of the squared norms of `p` and `q` is a square, and
the single squared norms need not be squares. -/
theorem kappa_spin_eq_iff_motion (x y x' y' : PythSpinor) :
    Omega.Iff
      (IntRatio.Equivalent (PythSpinor.kappa_spin x y) (PythSpinor.kappa_spin x' y'))
      (Omega.Exists (fun p : Quaternion => Omega.Exists (fun q : Quaternion =>
        Omega.Exists (fun c : Omega.Int =>
          Omega.And (Omega.Not (Omega.Eq c Omega.Int.zero))
            (Omega.And (Omega.Eq ((p.dot p).mul (q.dot q)) (c.mul c))
              (Omega.And
                (Omega.Eq
                  (Quaternion.scale (Omega.Int.ofNat x'.radius) ((p.mul x.num).mul q))
                  (Quaternion.scale (c.mul (Omega.Int.ofNat x.radius)) x'.num))
                (Omega.Eq
                  (Quaternion.scale (Omega.Int.ofNat y'.radius) ((p.mul y.num).mul q))
                  (Quaternion.scale (c.mul (Omega.Int.ofNat y.radius)) y'.num)))))))) :=
  PythSpinor.kappa_spin_equivalent_iff_exists_motion x y x' y'

end D5.S3.Quantum.AURICOmega.RationalSpinor.TwoSidedMotion
