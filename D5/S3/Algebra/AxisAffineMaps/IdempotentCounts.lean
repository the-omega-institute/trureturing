/- GID: D5/S3/Algebra/AxisAffineMaps/IdempotentCounts
   generality: G
   mirror-B: D5/B/S3/Algebra/AxisAffineMaps/IdempotentCounts
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Idempotent axiswise affine maps over a ring whose only idempotents are zero and one: their form, their number by kept axes, and the total that characterizes such rings. -/

module
prelude
public import OmegaMath.Algebra.Ring.AxisAffine.KeptAxes

/-! Idempotent axiswise affine maps, their form and their number.

An axiswise affine map has a multiplier `a` and a shift `b` on every axis `i` of `ι` and sends `x`
to `a i * x i + b i` there. The scalars form a ring that need not be commutative, given by its
operations, its laws and the relation `R.eqv` by which elements are compared. The composite of maps
is again of this form, and a map is idempotent when it equals its composite with itself. The map
`AxisAffine.keepOrPin R S b` keeps the axes where the Boolean function `S` is true and sends every
other axis `i` to `b i`.

`HasNumbering E n` says that the elements modulo the relation `E` can be numbered by the indices
below `n`, so the type is finite with a Boolean equality test. `HasCard E n` says that there are
exactly `n` elements modulo `E`, and `HasCount E P n` that exactly `n` of them satisfy `P`.

`AxisChoice ι Bool` says that nonempty conditions on a Boolean, one for every axis, are met by one
Boolean function on the axes.

The theorems apply proofs from `Omega.AxisAffine` of OmegaMath. The first one applies the proof for
one axis on every axis.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.AxisAffineMaps.IdempotentCounts

open Omega Omega.FiniteCount

universe u v

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}

/-- Let zero and one be different and the only idempotents of the ring, which may be infinite. The
axes may be infinite in number too, provided that nonempty conditions on a Boolean, one for every
axis, can be met by one Boolean function. For finitely many axes they always can. The maps that
keep the axes in `S` and pin the others to `b` are idempotent, and every idempotent map is one of
them, with its own shift as `b`. Two of these maps are equal exactly when they keep the same axes
and pin the others to equal values. The multiplier is one on exactly `r` axes when `S` has exactly
`r` elements, and only then. -/
theorem kept_axes_and_pinned_values (law : R.Laws)
    (choice : AxisChoice ι Omega.Bool) (nontrivial : Omega.Not (R.eqv R.zero R.one))
    (only : R.OnlyTrivialIdempotents) :
    Omega.And (∀ (S : ι → Omega.Bool) (b : ι → A),
        AxisAffine.Idempotent R (AxisAffine.keepOrPin R S b))
      (Omega.And (∀ P : AxisAffine ι A, AxisAffine.Idempotent R P →
          Omega.Exists fun S : ι → Omega.Bool =>
            AxisAffine.Same R P (AxisAffine.keepOrPin R S P.shift))
        (Omega.And (∀ (S S' : ι → Omega.Bool) (b b' : ι → A),
            Omega.Iff (AxisAffine.Same R (AxisAffine.keepOrPin R S b)
                (AxisAffine.keepOrPin R S' b'))
              (Omega.And (∀ i, Omega.Eq (S i) (S' i))
                (∀ i, Omega.Eq (S i) Omega.Bool.false → R.eqv (b i) (b' i))))
          (∀ (S : ι → Omega.Bool) (b : ι → A) (r : Omega.Nat),
            Omega.Iff (HasCount (Omega.Eq (α := ι))
                (fun i => R.eqv ((AxisAffine.keepOrPin R S b).mult i) R.one) r)
              (HasCount (Omega.Eq (α := ι)) (fun i => Omega.Eq (S i) Omega.Bool.true) r)))) :=
  have one_axis := AxisAffine.idempotents_are_kept_axes_and_pins (ι := FiniteIndex 1) law
    (hasNumbering_index 1) nontrivial only
  Omega.And.intro (fun S b i => one_axis.left (fun _ => S i) (fun _ => b i) .zero)
    (Omega.And.intro
      (fun P idempotent => choice
        (fun i t => Omega.And
          (R.eqv (P.mult i) (Omega.Bool.rec (motive := fun _ => A) R.zero R.one t))
          (R.eqv (P.shift i) (Omega.Bool.rec (motive := fun _ => A) (P.shift i) R.zero t)))
        (fun i => (one_axis.right.left ⟨fun _ => P.mult i, fun _ => P.shift i⟩
          (fun _ => idempotent i)).elim (fun S same => Omega.Exists.intro (S .zero) (same .zero))))
      (Omega.And.intro
        (fun S S' b b' =>
          have at_axis (i : ι) := one_axis.right.right.left (fun _ => S i) (fun _ => S' i)
            (fun _ => b i) (fun _ => b' i)
          Omega.Iff.intro
            (fun same => Omega.And.intro (fun i => ((at_axis i).mp (fun _ => same i)).left .zero)
              (fun i => ((at_axis i).mp (fun _ => same i)).right .zero))
            (fun agree i => (at_axis i).mpr
              (Omega.And.intro (fun _ => agree.left i) (fun _ => agree.right i)) .zero))
        (fun S _ _ =>
          have kept (i : ι) : Omega.Iff (R.eqv (Omega.Bool.rec (motive := fun _ => A)
              R.zero R.one (S i)) R.one) (Omega.Eq (S i) Omega.Bool.true) :=
            Omega.Bool.rec (motive := fun t => Omega.Iff
                (R.eqv (Omega.Bool.rec (motive := fun _ => A) R.zero R.one t) R.one)
                (Omega.Eq t Omega.Bool.true))
              (Omega.Iff.intro (fun same => Omega.False.elim (nontrivial same))
                (fun same => Omega.False.elim (Omega.Bool.ne_false_of_eq_true same (Omega.Eq.refl _))))
              (Omega.Iff.intro (fun _ => Omega.Eq.refl _) (fun _ => law.refl _)) (S i)
          Omega.Iff.intro (fun count => count.congr kept)
            (fun count => count.congr (fun i => (kept i).symm)))))

/-- Over a ring with `k` elements in which zero and one are different and the only idempotents,
exactly `C(n, r) * k ^ (n - r)` idempotent maps on `n` axes have multiplier one on exactly `r`
axes. For `r` above `n` the binomial coefficient is zero. -/
theorem count_by_kept_axes (law : R.Laws) {n k : Omega.Nat}
    (axes : HasNumbering (Omega.Eq (α := ι)) n) (scalars : HasCard R.eqv k)
    (nontrivial : Omega.Not (R.eqv R.zero R.one)) (only : R.OnlyTrivialIdempotents)
    (r : Omega.Nat) :
    HasCount (AxisAffine.Same R) (fun P : AxisAffine ι A =>
        Omega.And (AxisAffine.Idempotent R P)
          (HasCount (Omega.Eq (α := ι)) (fun i => R.eqv (P.mult i) R.one) r))
      (Omega.Nat.mul (Omega.Nat.binomial n r) (Omega.Nat.pow k (Omega.Nat.sub n r))) :=
  AxisAffine.card_idempotents_of_rank law axes scalars nontrivial only r

/-- On `n ≥ 1` axes over a ring with `k` elements there are exactly `(1 + k) ^ n` idempotent maps
if and only if zero and one are different and the only idempotents of the ring. -/
theorem total_count_iff (law : R.Laws) {n k : Omega.Nat}
    (axes : HasNumbering (Omega.Eq (α := ι)) n) (positive : Omega.Nat.lt Omega.Nat.zero n)
    (scalars : HasCard R.eqv k) :
    Omega.Iff (HasCount (AxisAffine.Same R) (AxisAffine.Idempotent (ι := ι) R)
        (Omega.Nat.pow (Omega.Nat.add Omega.Nat.zero.succ k) n))
      (Omega.And (Omega.Not (R.eqv R.zero R.one)) R.OnlyTrivialIdempotents) :=
  AxisAffine.card_idempotents_eq_iff law axes positive scalars

end D5.S3.Algebra.AxisAffineMaps.IdempotentCounts
