/- GID: D5/S3/Geometry/FiniteGeometry/CoordinateSpaceOrthocomplements
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/CoordinateSpaceOrthocomplements
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Over a finite division ring the subspaces of the coordinate space with d coordinates have an orthocomplement exactly for d at most one, and for d equal to two with an odd number of scalars. -/

module
prelude
public import OmegaMath.Geometry.FiniteGeometry.Orthocomplement

/-! Orthocomplements of the subspaces of a coordinate space over a finite division ring.

The scalars form a ring in which one differs from zero and every nonzero element has a left
inverse. Multiplication need not be commutative. `HasNumbering R.eqv q` says that the ring has
exactly `q` elements and a Boolean equality test. Vectors have `d` coordinates, scalars multiply
from the left, and a subspace is given by its Boolean membership function. `Le U W` says that every
vector of `U` lies in `W`, `Same U W` that the two have the same vectors, and `U.IsLine` that `U`
consists of the multiples of one nonzero vector. A map on subspaces is `Reversing` when it reverses
inclusions. An orthocomplement is a reversing map that is its own inverse and sends every subspace
`U` to a complement: only zero lies in both, and every vector is a sum of a vector from each.

The theorems apply proofs from `Omega.FiniteGeometry` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Geometry.FiniteGeometry.CoordinateSpaceOrthocomplements

open Omega Omega.FiniteCount Omega.FiniteGeometry Omega.FiniteGeometry.Subspace

universe u

variable {A : Type u} {relation : A → A → Prop} {R : RingOps A relation} {d q : Omega.Nat}

/-- Let `d ≥ 3`, and let `perp` be a map on the subspaces that reverses inclusions and has an
inverse that reverses inclusions. Then some one-dimensional subspace `U` lies in `perp U`. The map
`perp` need not be its own inverse, and it need not send subspaces to complements. -/
theorem self_orthogonal_line (law : R.Laws) (division : R.IsDivision)
    (scalars : HasNumbering R.eqv q) (three : Omega.Nat.le Omega.Nat.zero.succ.succ.succ d)
    (perp inverse : Subspace R d → Subspace R d) (reversing : Reversing perp)
    (inverse_reversing : Reversing inverse) (left : ∀ U, Same (inverse (perp U)) U)
    (right : ∀ U, Same (perp (inverse U)) U) :
    Omega.Exists fun U : Subspace R d => Omega.And U.IsLine (Le U (perp U)) :=
  exists_self_orthogonal law division scalars three perp inverse reversing inverse_reversing left
    right

/-- The subspaces have an orthocomplement exactly when `d ≤ 1`, or `d = 2` and the number of
scalars is odd. -/
theorem orthocomplement_iff (law : R.Laws) (division : R.IsDivision)
    (scalars : HasNumbering R.eqv q) :
    Omega.Iff (Omega.Exists fun perp : Subspace R d → Subspace R d => IsOrthocomplement perp)
      (Omega.Or (Omega.Nat.le d Omega.Nat.zero.succ)
        (Omega.And (Omega.Eq d Omega.Nat.zero.succ.succ)
          (Omega.Exists fun k => Omega.Eq q (Omega.Nat.mul Omega.Nat.zero.succ.succ k).succ))) :=
  exists_orthocomplement_iff law division scalars

end D5.S3.Geometry.FiniteGeometry.CoordinateSpaceOrthocomplements
