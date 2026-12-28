/- GID: D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The bi-invariant kernel on groups of unit rational quaternions, and the overlaps and reading differences that two of their points can have. -/

module
prelude
public import OmegaMath.Algebra.OrderedRing.Field
public import OmegaMath.Algebra.OrderedRing.RatioCone
public import OmegaMath.Algebra.Quaternion.RationalReadings

/-! Readings on groups of unit quaternions with rational coordinates.

For ratios `a` and `b`, `Point a b` consists of the quaternions of norm one with rational
coordinates and with `i ^ 2 = -a`, `j ^ 2 = -b` and `i * j = -(j * i)`. The coordinates have the
weights `1`, `a`, `b` and `a * b` in the norm and in the inner product. `group a b` is
multiplication on these points, and points are compared coordinate by coordinate. The kernel is
`K x y = (1 + ⟨x, y⟩) / 2`.

A kernel is a `SeparatedBiInvariantKernel` when it respects the comparison of points, is symmetric,
has values between zero and one, has the value one exactly at equal points, is positive
semidefinite, and does not change when both points are multiplied by the same element, on the left
or on the right. Its quadratic forms are nonnegative over every commutative ring in the lowest
universe with a compatible notion of nonnegative element and a map from the ratios; this is the
meaning of positive semidefinite here. Ratios are compared by value. The theorems apply proofs from
`Omega.RationalQuat`, `Omega.FieldOps` and `Omega.OrderedRingOps` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.RationalSpinor.UnitGroupReadings

open Omega (FiniteRatio FieldOps OrderedRingOps WeightedQuat SeparatedBiInvariantKernel
  rationalRing)
open Omega.RationalQuat (Point group kernel half)

/-- For positive weights the unit quaternions form a group and `K` is a separated, bi-invariant and
positive semidefinite kernel on it. The group is not commutative, and `K` is zero at the unit and
some element. -/
theorem kernel_on_unit_group {a b : FiniteRatio} (first : FiniteRatio.Lt FiniteRatio.zero a)
    (second : FiniteRatio.Lt FiniteRatio.zero b) :
    Omega.And (group a b).Laws
      (Omega.And (SeparatedBiInvariantKernel (group a b) kernel)
        (Omega.And
          (Omega.Exists (fun u : Point a b => Omega.Exists (fun v : Point a b =>
            Omega.Not ((group a b).eqv ((group a b).mul u v) ((group a b).mul v u)))))
          (Omega.Exists (fun p : Point a b =>
            (kernel (group a b).one p).Equivalent FiniteRatio.zero)))) :=
  Omega.And.intro (Omega.UnitQuat.group_laws Omega.rationalRingLaws)
    (Omega.And.intro (Omega.RationalQuat.kernel_separated first second)
      (Omega.And.intro
        (Omega.Exists.intro _ (Omega.Exists.intro _
          (Omega.RationalQuat.turns_not_commuting first second)))
        (Omega.Exists.intro _ (Omega.RationalQuat.kernel_neg_one a b))))

/-- A quarter of the norm of `x + y` is `K x y`, and a quarter of the norm of `x - y` is
`1 - K x y`. The weights are arbitrary ratios. -/
theorem kernel_is_quarter_norm {a b : FiniteRatio} (x y : Point a b) :
    Omega.And
      (((half.mul half).mul (WeightedQuat.norm rationalRing a b
          (WeightedQuat.add rationalRing x.val
            (WeightedQuat.scale rationalRing FiniteRatio.one y.val)))).Equivalent (kernel x y))
      (((half.mul half).mul (WeightedQuat.norm rationalRing a b
          (WeightedQuat.add rationalRing x.val
            (WeightedQuat.scale rationalRing FiniteRatio.one.neg y.val)))).Equivalent
        (FiniteRatio.one.sub (kernel x y))) :=
  Omega.And.intro (Omega.RationalQuat.kernel_eq_norm_add x y)
    (Omega.RationalQuat.one_sub_kernel_eq_norm_sub x y)

/-- Let `t` and `d` be ratios with `0 ≤ t` and `d ^ 2 ≤ 1 - t`. For some positive weights the unit
quaternions form a noncommutative group on which `K` is a separated, bi-invariant and positive
semidefinite kernel that is zero at the unit and some element. The group has elements `y` and `z`
with `K 1 y = t`, `K 1 z = (1 + d) / 2` and `K y z = (1 - d) / 2`. -/
theorem group_with_prescribed_readings (t d : FiniteRatio)
    (overlap : FiniteRatio.Le FiniteRatio.zero t)
    (difference : FiniteRatio.Le (d.mul d) (FiniteRatio.one.sub t)) :
    Omega.Exists (fun a : FiniteRatio => Omega.Exists (fun b : FiniteRatio =>
      Omega.And
        (Omega.And (FiniteRatio.Lt FiniteRatio.zero a) (FiniteRatio.Lt FiniteRatio.zero b))
        (Omega.And (group a b).Laws
          (Omega.And (SeparatedBiInvariantKernel (group a b) kernel)
            (Omega.And
              (Omega.Exists (fun p : Point a b =>
                (kernel (group a b).one p).Equivalent FiniteRatio.zero))
              (Omega.And
                (Omega.Exists (fun u : Point a b => Omega.Exists (fun v : Point a b =>
                  Omega.Not
                    ((group a b).eqv ((group a b).mul u v) ((group a b).mul v u)))))
                (Omega.Exists (fun y : Point a b => Omega.Exists (fun z : Point a b =>
                  Omega.And ((kernel (group a b).one y).Equivalent t)
                    (Omega.And
                      ((kernel (group a b).one z).Equivalent
                        (half.mul (FiniteRatio.one.add d)))
                      ((kernel y z).Equivalent
                        (half.mul (FiniteRatio.one.sub d))))))))))))) :=
  Omega.RationalQuat.exists_rational_group_kernel_with_readings t d overlap difference

/-- Positive weights and unit quaternions `y` and `z` with `K 1 y = t`, `K 1 z = (1 + d) / 2` and
`K y z = (1 - d) / 2` exist exactly when `0 ≤ t` and `d ^ 2 ≤ 1 - t`. -/
theorem readings_exist_iff (t d : FiniteRatio) :
    Omega.Iff
      (Omega.Exists (fun a : FiniteRatio => Omega.Exists (fun b : FiniteRatio =>
        Omega.And (FiniteRatio.Lt FiniteRatio.zero a)
          (Omega.And (FiniteRatio.Lt FiniteRatio.zero b)
            (Omega.Exists (fun y : Point a b => Omega.Exists (fun z : Point a b =>
              Omega.And ((kernel (group a b).one y).Equivalent t)
                (Omega.And
                  ((kernel (group a b).one z).Equivalent (half.mul (FiniteRatio.one.add d)))
                  ((kernel y z).Equivalent (half.mul (FiniteRatio.one.sub d)))))))))))
      (Omega.And (FiniteRatio.Le FiniteRatio.zero t)
        (FiniteRatio.Le (d.mul d) (FiniteRatio.one.sub t))) :=
  Omega.RationalQuat.exists_quaternion_overlap_contrast t d

/-- Let `f` be a field in the lowest universe with a linear order `o` that has a Boolean test, and
send a ratio to its numerator times the inverse of its denominator in the field. For positive
weights, finitely many unit quaternions `x 0`, ..., `x (n - 1)` and arbitrary coefficients `w` in
the field, the sum of `w i * K (x i) (x j) * w j` over all `i, j < n` is not negative. -/
theorem quadratic_forms_nonnegative {A : Type} {relation : A → A → Prop}
    {f : FieldOps A relation} (law : f.Laws) {o : OrderedRingOps A relation} (order : o.Laws)
    (same : Omega.Eq o.ring f.ring) {a b : FiniteRatio}
    (first : FiniteRatio.Lt FiniteRatio.zero a) (second : FiniteRatio.Lt FiniteRatio.zero b)
    (n : Omega.Nat) (x : Omega.Nat → Point a b) (w : Omega.Nat → A) :
    o.le f.ring.zero
      (Omega.quadraticForm f.ring (fun i j => f.ratioCast (kernel (x i) (x j))) w n) :=
  have image := law.ratioCast_isRingMap order same
  Omega.Eq.subst (motive := fun r => o.le r.zero
      (Omega.quadraticForm r (fun i j => f.ratioCast (kernel (x i) (x j))) w n)) same
    (order.quadraticForm_nonneg image.left
      (Omega.Eq.subst (motive := fun r => ∀ x y : FiniteRatio,
        r.eqv (f.ratioCast (x.add y)) (r.add (f.ratioCast x) (f.ratioCast y))) same.symm
          image.right.left)
      (Omega.Eq.subst (motive := fun r => ∀ x y : FiniteRatio,
        r.eqv (f.ratioCast (x.mul y)) (r.mul (f.ratioCast x) (f.ratioCast y))) same.symm
          image.right.right.left)
      (Omega.Eq.subst (motive := fun r => r.eqv (f.ratioCast FiniteRatio.one) r.one) same.symm
        image.right.right.right)
      (Omega.RationalQuat.kernel_separated first second).semidefinite n x w)

end D5.S3.Quantum.AURICOmega.RationalSpinor.UnitGroupReadings
