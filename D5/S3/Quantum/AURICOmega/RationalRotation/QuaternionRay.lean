/- GID: D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Every rational rotation of three-space is the rotation of integer quaternions on exactly one rational ray, is a Cayley matrix or a half-turn according to the scalar part, and has a rational unit quaternion on its ray exactly when the squared norm is a rational square. -/

module
prelude
public import OmegaMath.Geometry.Cayley3D.Composition
public import OmegaMath.Ternion.Heap.UnitRepresentative

/-! Rational rotation matrices and the rational rays of integer quaternions.

For an integer quaternion `p` that is not zero, `adjointMatrix p` is the rational matrix of the
rotation that sends `v` to `p v p̄ / |p|²`. Two nonzero quaternions lie on one rational ray,
`Ternion.RayEquiv a b`, when `k a = l b` for some nonzero integers `k` and `l`. A `PythSpinor` is an
integer quaternion with a positive integer whose square is its squared norm, and it represents a
rational unit quaternion.

The theorems apply proofs from `Omega.Geometry.Cayley3D` and `Omega.PythSpinor` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay

open Omega Omega.Geometry.Cayley3D

/-- The matrix of `p` acts on rational vectors as the adjoint action of `p`, and the conjugate
quaternion has the transposed matrix. For `p = 0` both matrices are zero, because the denominator
zero is replaced by one. -/
theorem adjoint_matrix_conj (p : Quaternion) :
    Omega.And (∀ v : RatVec3, Omega.Eq ((adjointMatrix p).apply v) (Ad p v))
      (Omega.Eq (adjointMatrix p.conj) (adjointMatrix p).transpose) :=
  Omega.And.intro (adjointMatrix_apply p) (adjointMatrix_conj p)

/-- The rotation of the quaternion with scalar part `t` and vector part `v` is the Cayley matrix of
`v / t` when `t` is not zero. When the scalar part is zero it is the half-turn
`2 v vᵀ / (v·v) - I`. For `v = 0` both sides of the second clause are zero by the same convention.
-/
theorem adjoint_matrix_scalar_cases (v : Vec3) :
    Omega.And
      (∀ t : Omega.Int, Omega.Not (Omega.Eq t Omega.Int.zero) →
        RatMat3.Equiv (Cayley (RatVec3.divide v t)) (adjointMatrix ⟨t, v.x, v.y, v.z⟩))
      (Omega.Eq (halfTurn v) (adjointMatrix ⟨Omega.Int.zero, v.x, v.y, v.z⟩)) :=
  Omega.And.intro (cayley_divide v) (halfTurn_eq_adjointMatrix v)

/-- A rational matrix is special orthogonal exactly when it is the rotation of a nonzero integer
quaternion `p`, and then the nonzero integer quaternions with this rotation are exactly those on
the rational ray of `p`. -/
theorem special_orthogonal_iff_unique_ray (r : RatMat3) :
    Omega.Iff r.SpecialOrthogonal
      (Omega.Exists (fun p : Quaternion =>
        Omega.And p.Nonzero
          (Omega.And (RatMat3.Equiv (adjointMatrix p) r)
            (∀ q : Quaternion, q.Nonzero →
              Omega.Iff (RatMat3.Equiv (adjointMatrix q) r) (Ternion.RayEquiv q p))))) :=
  Omega.Iff.intro (existsUnique_ray r) (fun h =>
    (specialOrthogonal_iff_exists_adjointMatrix r).mpr (h.elim (fun p hp =>
      Omega.Exists.intro p (Omega.And.intro hp.left hp.right.left))))

/-- A rational special orthogonal matrix has trace minus one exactly when it is a half-turn about
a nonzero integer axis. The vector `halfTurnAxis r`, a row of `r + I` with a nonzero diagonal entry
over the denominator of `r`, is then such an axis. -/
theorem trace_neg_one_iff_half_turn (r : RatMat3) (rotation : r.SpecialOrthogonal) :
    Omega.And
      (Omega.Iff (Omega.Eq ((Omega.Int.ofNat r.den).add r.num.trace) Omega.Int.zero)
        (Omega.Exists (fun n : Vec3 =>
          Omega.And n.pure.Nonzero (RatMat3.Equiv r (halfTurn n)))))
      (Omega.Eq ((Omega.Int.ofNat r.den).add r.num.trace) Omega.Int.zero →
        Omega.And (halfTurnAxis r).pure.Nonzero
          (RatMat3.Equiv r (halfTurn (halfTurnAxis r)))) :=
  Omega.And.intro (trace_neg_one_iff_halfTurn r rotation) (halfTurnAxis_spec r rotation)

/-- The rational ray of a nonzero integer quaternion `p` contains a rational unit quaternion
exactly when the squared norm of `p` is the square of a rational number. The ray then contains
exactly two rational unit quaternions, which are different and opposite to each other. -/
theorem unit_on_ray_iff (p : Quaternion) (nonzero : p.Nonzero) :
    Omega.Iff
      (Omega.Exists (fun m : Omega.Nat => Omega.Exists (fun n : Omega.Nat =>
        Omega.And (Omega.Not (Omega.Eq n Omega.Nat.zero))
          (Omega.Eq (p.normSq.mul (n.mul n)) (m.mul m)))))
      (Omega.Exists (fun u : PythSpinor =>
        Omega.And (Ternion.RayEquiv u.num p)
          (Omega.And (Omega.Not (PythSpinor.Equivalent u u.neg))
            (∀ v : PythSpinor,
              Omega.Iff (Ternion.RayEquiv v.num p)
                (Omega.Or (PythSpinor.Equivalent v u) (PythSpinor.Equivalent v u.neg)))))) :=
  PythSpinor.exists_unit_on_ray_iff p nonzero

end D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay
