/- GID: D5/S3/Quantum/AURICOmega/RationalSpinor/CayleyLiftFibers
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalSpinor/CayleyLiftFibers
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The homogeneous Cayley lift from nonzero integer quaternions to rational unit quaternions is surjective, sends every input with first coordinate zero to minus one, and otherwise separates rational rays. -/

module
prelude
public import OmegaMath.Ternion.Heap.CayleyLiftSurjective

/-! The image and the fibers of the homogeneous Cayley lift.

For a nonzero integer quaternion `(a, b, c, d)` let `s = b² + c² + d²`. The lift `Phi a b c d` is
the rational unit quaternion with numerator `(a² - s, 2ab, 2ac, 2ad)` and radius `a² + s`. A
`PythSpinor` need not be in lowest terms, and `PythSpinor.Equivalent` is equality of the represented
unit quaternions.

The theorems apply proofs from `Omega.PythSpinor` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.RationalSpinor.CayleyLiftFibers

open Omega

/-- Every rational unit quaternion `u = (w, x, y, z) / r` is a value of the Cayley lift. When
`r + w` is not zero, `(r + w, x, y, z)` is an input with value `u`. Otherwise `u` is minus one and
`(0, 1, 0, 0)` is an input with value `u`. -/
theorem cayley_lift_surjective (u : PythSpinor) :
    Omega.Exists (fun q : Quaternion => Omega.Exists (fun h : q.Nonzero =>
      Omega.And (PythSpinor.Equivalent (PythSpinor.Phi q.w q.x q.y q.z h) u)
        (Omega.Or
          (Omega.And
            (Omega.Not
              (Omega.Eq ((Omega.Int.ofNat u.radius).add u.num.w) Omega.Int.zero))
            (Omega.Eq q u.polarShift))
          (Omega.And (PythSpinor.Equivalent u PythSpinor.antipode)
            (Omega.Eq q ⟨Omega.Int.zero, Omega.Int.one, Omega.Int.zero, Omega.Int.zero⟩))))) :=
  PythSpinor.phi_surjective u

/-- Every nonzero input with first coordinate zero is lifted to minus one. Two nonzero inputs have
the same lift exactly when they lie on one rational ray or both have first coordinate zero. -/
theorem cayley_lift_fibers (p : Quaternion) (hp : p.Nonzero) :
    Omega.And
      (Omega.Eq p.w Omega.Int.zero →
        PythSpinor.Equivalent (PythSpinor.Phi p.w p.x p.y p.z hp) PythSpinor.antipode)
      (∀ (q : Quaternion) (hq : q.Nonzero),
        Omega.Iff
          (PythSpinor.Equivalent (PythSpinor.Phi p.w p.x p.y p.z hp)
            (PythSpinor.Phi q.w q.x q.y q.z hq))
          (Omega.Or (Ternion.RayEquiv p q)
            (Omega.And (Omega.Eq p.w Omega.Int.zero) (Omega.Eq q.w Omega.Int.zero)))) :=
  Omega.And.intro (PythSpinor.phi_equator p hp)
    (fun q hq => PythSpinor.phi_equivalent_iff p q hp hq)

end D5.S3.Quantum.AURICOmega.RationalSpinor.CayleyLiftFibers
