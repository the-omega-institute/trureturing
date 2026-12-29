/- GID: D5/S3/LinearAlgebra/Matrix/DifferenceArrays
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/DifferenceArrays
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A square array over a commutative ring consists of the differences of a family exactly when it adds along three indices, and the family is unique up to a shift. -/

module
prelude
public import OmegaMath.Matrix.DifferenceArray

/-! Square arrays that come from the differences of one family of ring elements.

A commutative ring is given by its operations `r` and a congruence relation `r.eqv` that plays the
part of equality. The index set `I` is arbitrary, with one chosen index `base`. A complex array is
given by its real part `a` and its imaginary part `b`.

The theorems apply proofs from `Omega.DifferenceArray` of OmegaMath.
-/

noncomputable section

@[expose] public section

universe u

namespace D5.S3.LinearAlgebra.Matrix.DifferenceArrays

open Omega
open Omega.DifferenceArray

variable {A : Type} {relation : A → A → Prop} {I : Type u}

/-- An array `v` consists of the differences `s j - s k` of a family `s` exactly when
`v j k + v k l = v j l` for all indices. Two families with the same differences differ by one
constant. -/
theorem array_of_differences_iff (r : CommRingOps A relation) (law : r.Laws) (base : I) :
    Omega.And
      (∀ v : I → I → A,
        Omega.Iff (∀ j k l, r.eqv (r.add (v j k) (v k l)) (v j l))
          (Omega.Exists (fun s : I → A => ∀ j k, r.eqv (v j k) (r.sub (s j) (s k)))))
      (∀ s t : I → A, (∀ j k, r.eqv (r.sub (s j) (s k)) (r.sub (t j) (t k))) →
        Omega.Exists (fun c : A => ∀ j, r.eqv (s j) (r.add (t j) c))) :=
  Omega.And.intro (exists_differences_iff r law base) (differences_unique r law base)

/-- Let `a` and `b` be the real and the imaginary part of an array `W`, and let `c` be a unit of the
ring. The real part is one everywhere and `W j k + W k l - W j l = 1` holds for all indices exactly
when a family `s` with `W j k = 1 - i c (s j - s k)` exists. For real numbers and `c = 1/α` with
`α > 0` these are the entrywise reciprocals of the matrices `α / (α - i (s j - s k))`. -/
theorem reciprocal_array_iff (r : CommRingOps A relation) (law : r.Laws) (base : I) (c d : A)
    (unit : r.eqv (r.mul c d) r.one) (a b : I → I → A) :
    Omega.Iff
      (Omega.And (∀ j k, r.eqv (a j k) r.one)
        (∀ j k l, Omega.And (r.eqv (r.sub (r.add (a j k) (a k l)) (a j l)) r.one)
          (r.eqv (r.sub (r.add (b j k) (b k l)) (b j l)) r.zero)))
      (Omega.Exists (fun s : I → A => ∀ j k, Omega.And (r.eqv (a j k) r.one)
        (r.eqv (b j k) (r.neg (r.mul c (r.sub (s j) (s k))))))) :=
  exists_family_iff_of_parts r law base c d unit a b

end D5.S3.LinearAlgebra.Matrix.DifferenceArrays
