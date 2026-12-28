/- GID: D5/S3/Algebra/ThreeAxisWords
   generality: I
   mirror-B: D5/B/S3/Algebra/ThreeAxisWords
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The monoid of axiswise affine maps on three axes over the field with four elements, its codes, and absorption of idempotent words. -/

module
prelude
public import OmegaMath.Algebra.ClosedWord.Absorption
public import OmegaMath.Algebra.ClosedWord.Code

/-! Words `(a, b)` of two vectors with three coordinates in the field with four elements.

A word acts on vectors by `x ↦ a * x + b`, computed on each axis separately. The product of words is
`(a, b) ⋆ (c, d) = (a * c, a * d + b)`. A vector `(x₁, x₂, x₃)` has the code
`x₁ + 4 * x₂ + 16 * x₃`, and the word `(a, b)` has the code `64 * a + b` in the codes of `a` and
`b`.

The theorems apply proofs from `Omega.ClosedWord` of OmegaMath.
-/

public section

namespace D5.S3.Algebra.ThreeAxisWords

open Omega
open Omega.ClosedWord

/-- Words form a monoid of maps. The product of two words acts as the composite of their actions,
with the right word applied first, and the word `unit` acts as the identity. The product is
associative and `unit` is a unit on both sides. -/
theorem monoid_of_actions :
    Omega.And (∀ (P Q : Word) (x : Point), Omega.Eq ((P.comp Q).act x) (P.act (Q.act x)))
      (Omega.And (∀ x : Point, Omega.Eq (Word.unit.act x) x)
        (Omega.And (∀ P Q R : Word, Omega.Eq ((P.comp Q).comp R) (P.comp (Q.comp R)))
          (Omega.And (∀ P : Word, Omega.Eq (Word.unit.comp P) P)
            (∀ P : Word, Omega.Eq (P.comp Word.unit) P)))) :=
  Omega.And.intro Word.act_comp (Omega.And.intro Word.act_unit (Omega.And.intro Word.comp_assoc
    (Omega.And.intro Word.unit_comp Word.comp_unit)))

/-- Two values determine a word. The value of a word at the zero vector is its shift, and the sum of
the values at the vector `(1, 1, 1)` and at the zero vector is its multiplier. Hence two words are
equal exactly when their actions agree at these two vectors. In particular, different words act
differently. -/
theorem word_determined_by_two_values :
    Omega.And (∀ P : Word, Omega.And (Omega.Eq (P.act Point.zero) P.shift)
        (Omega.Eq ((P.act Point.one).add (P.act Point.zero)) P.mult))
      (∀ P Q : Word, Omega.Iff (Omega.Eq P Q)
        (Omega.And (Omega.Eq (P.act Point.zero) (Q.act Point.zero))
          (Omega.Eq (P.act Point.one) (Q.act Point.one)))) :=
  Omega.And.intro (fun P => Omega.And.intro (Word.act_zero P) (Word.act_one_add_act_zero P))
    Word.eq_iff_act_zero_one

/-- Words are the numbers below `4096`. Two words with the same code are equal, a number is the code
of a word exactly when it is below `4096`, and the unit word has the code `1344`. -/
theorem codes_below_4096 :
    Omega.And (∀ P Q : Word, Omega.Iff (Omega.Eq P.code Q.code) (Omega.Eq P Q))
      (Omega.And (∀ n : Omega.Nat, Omega.Iff (Omega.Exists fun P : Word => Omega.Eq P.code n)
          (Omega.Nat.lt n 4096))
        (Omega.Eq Word.unit.code 1344)) :=
  Omega.And.intro Word.code_eq_iff (Omega.And.intro Word.exists_code_iff Word.code_unit)

/-- Absorption of idempotent words. A word keeps an axis when its multiplier on that axis is one.
For words `P` and `Q` that are equal to their own squares, `P ⋆ Q = P` holds exactly when `Q` keeps
every axis that `P` keeps. -/
theorem idempotent_absorption_iff {P Q : Word} (idempotentP : P.Idempotent)
    (idempotentQ : Q.Idempotent) :
    Omega.Iff (Omega.Eq (P.comp Q) P) (∀ i, P.Keeps i → Q.Keeps i) :=
  Word.comp_eq_left_iff_keeps idempotentP idempotentQ

end D5.S3.Algebra.ThreeAxisWords
