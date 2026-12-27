/- GID: D5/S3/Algebra/FourElementField
   generality: I
   mirror-B: D5/B/S3/Algebra/FourElementField
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The field with four elements in two-bit coordinates, with addition computed on each bit. -/

module
prelude
public import OmegaMath.Algebra.SmallField.F4

/-! The field with four elements, written with two bits.

The type `F4` has the elements `0`, `1`, `ω` and `ω + 1`, which are named `zero`, `one`, `two` and
`three` after their codes. The code is twice the high bit plus the low bit.

The theorems apply proofs from `Omega.F4` of OmegaMath.
-/

public section

namespace D5.S3.Algebra.FourElementField

open Omega

/-- The field laws. Addition and multiplication satisfy the laws of a commutative ring with the zero
`zero` and the one `one`. The product of `a` with `inv a` is one exactly when `a` is not zero, the
cube of `a` is one exactly when `a` is not zero, and `two` is a root of `ω² = ω + 1`. -/
theorem field_laws :
    Omega.And F4.ring.Laws
      (Omega.And (∀ a : F4, Omega.Iff (Omega.Eq (a.mul a.inv) F4.one)
          (Omega.Not (Omega.Eq a F4.zero)))
        (Omega.And (∀ a : F4, Omega.Iff (Omega.Eq ((a.mul a).mul a) F4.one)
            (Omega.Not (Omega.Eq a F4.zero)))
          (Omega.Eq (F4.two.mul F4.two) (F4.two.add F4.one)))) :=
  Omega.And.intro F4.ringLaws
    (Omega.And.intro F4.mul_inv_iff (Omega.And.intro F4.cube_eq_one_iff F4.two_mul_two))

/-- Addition is exclusive or on the codes. The code of an element is twice its high bit plus its low
bit. The high bit of a sum is the sum modulo two of the high bits, and the low bit is the sum modulo
two of the low bits. -/
theorem addition_is_bitwise (a b : F4) :
    Omega.And
      (Omega.Eq a.code (Omega.Nat.add (Omega.Nat.mul 2 (Omega.Bool.rec 0 1 a.high))
        (Omega.Bool.rec 0 1 a.low)))
      (Omega.Eq (a.add b) (F4.ofBits ((F2.ofBool a.high).add (F2.ofBool b.high)).toBool
        ((F2.ofBool a.low).add (F2.ofBool b.low)).toBool)) :=
  Omega.And.intro (F4.code_eq_bits a) (F4.add_eq_bits a b)

end D5.S3.Algebra.FourElementField
