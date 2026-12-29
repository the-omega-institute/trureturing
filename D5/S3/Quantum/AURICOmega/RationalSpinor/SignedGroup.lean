/- GID: D5/S3/Quantum/AURICOmega/RationalSpinor/SignedGroup
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalSpinor/SignedGroup
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Signed rational unit quaternions form a group under the quaternion product, and the operation x ȳ z on them satisfies the heap laws with signs. -/

module
prelude
public import OmegaMath.Algebra.Heap.Instances

/-! The group and the ternary operation of signed rational unit quaternions.

The theorem applies proofs from `Omega.PythSpinor` of OmegaMath. A `PythSpinor` is an integer
quaternion with a positive integer radius whose square is the squared norm, so it represents a unit
quaternion with rational coordinates. `PythSpinor.Equivalent` is equality of the represented
quaternions, sign included, so a quaternion and its antipode are different.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.RationalSpinor.SignedGroup

/-- Signed rational unit quaternions satisfy the group laws, with the quaternion product, the unit
quaternion one and the conjugate as inverse. The operation `[x, y, z] = x ȳ z` satisfies
`[x, x, z] = z`, `[x, z, z] = x` and `[[x, y, z], u, v] = [x, y, [z, u, v]]`, signs included. -/
theorem signed_group_and_heap_laws (x y z u v : Omega.PythSpinor) :
    Omega.And Omega.PythSpinor.groupOps.Laws
      (Omega.And (((x.mul x.conj).mul z).Equivalent z)
        (Omega.And (((x.mul z.conj).mul z).Equivalent x)
          (((((x.mul y.conj).mul z).mul u.conj).mul v).Equivalent
            ((x.mul y.conj).mul ((z.mul u.conj).mul v))))) :=
  ⟨Omega.PythSpinor.groupOps_laws, Omega.PythSpinor.heap_laws.tri_self_left x z,
    Omega.PythSpinor.heap_laws.tri_self_right x z, Omega.PythSpinor.heap_laws.tri_assoc x y z u v⟩

end D5.S3.Quantum.AURICOmega.RationalSpinor.SignedGroup
