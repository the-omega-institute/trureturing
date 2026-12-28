/- GID: D5/S3/Algebra/ThreeAxisWordImages
   generality: I
   mirror-B: D5/B/S3/Algebra/ThreeAxisWordImages
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: On three axes over the field with four elements the idempotent words correspond to the sets with prescribed values on some axes, every word has the image of an idempotent word, and idempotent words commute exactly when they fix a common vector. -/

module
prelude
public import OmegaMath.Algebra.Ring.AxisAffine.ClosedWord

/-! Images of words `(a, b)` of two vectors with three coordinates in the field with four elements.

A word acts on vectors by `x ↦ a * x + b`, computed on each axis separately. The product of words is
`(a, b) ⋆ (c, d) = (a * c, a * d + b)`, and a word is idempotent when `P ⋆ P = P`. The image of `P`
consists of the vectors `P.act y`.

The theorems apply proofs from `Omega.ClosedWord` of OmegaMath, which come from the theorems on
axiswise affine maps over an arbitrary ring.
-/

public section

namespace D5.S3.Algebra.ThreeAxisWordImages

open Omega
open Omega.ClosedWord

/-- The images of the idempotent words are exactly the sets of all vectors with prescribed values on
some of the three axes, and each such set is the image of exactly one idempotent word. The
prescribed axes are given by a function `J` to the Booleans and the values by a vector `c`. -/
theorem idempotent_images_are_flats :
    Omega.And
      (∀ P : Word, P.Idempotent →
        Omega.Exists fun J : Axis → Omega.Bool => Omega.Exists fun c : Point =>
          ∀ x, Omega.Iff (Omega.Exists fun y => Omega.Eq (P.act y) x)
            (∀ i, Omega.Eq (J i) Omega.Bool.true → Omega.Eq (x.get i) (c.get i)))
      (Omega.And
        (∀ P Q : Word, P.Idempotent → Q.Idempotent →
          (∀ x, Omega.Iff (Omega.Exists fun y => Omega.Eq (P.act y) x)
            (Omega.Exists fun y => Omega.Eq (Q.act y) x)) → Omega.Eq P Q)
        (∀ (J : Axis → Omega.Bool) (c : Point),
          Omega.Exists fun P : Word => Omega.And P.Idempotent
            (∀ x, Omega.Iff (Omega.Exists fun y => Omega.Eq (P.act y) x)
              (∀ i, Omega.Eq (J i) Omega.Bool.true → Omega.Eq (x.get i) (c.get i))))) :=
  Omega.And.intro (fun _ idempotent => Word.image_eq_flat idempotent)
    (Omega.And.intro
      (fun _ _ idempotentP idempotentQ => Word.eq_of_image_eq idempotentP idempotentQ)
      (fun J c => Omega.Exists.elim (Word.exists_unique_image_eq_flat J c)
        (fun P unique => Omega.Exists.intro P unique.left)))

/-- The image of every word, idempotent or not, is the image of an idempotent word. -/
theorem every_image_is_idempotent_image (P : Word) :
    Omega.Exists fun E : Word => Omega.And E.Idempotent
      (∀ x, Omega.Iff (Omega.Exists fun y => Omega.Eq (E.act y) x)
        (Omega.Exists fun y => Omega.Eq (P.act y) x)) :=
  Word.exists_idempotent_image P

/-- Two idempotent words commute exactly when some vector is fixed by both, and also exactly when
the image of their product is the intersection of their images. -/
theorem idempotent_words_commute_iff {P Q : Word} (idempotentP : P.Idempotent)
    (idempotentQ : Q.Idempotent) :
    Omega.And
      (Omega.Iff (Omega.Eq (P.comp Q) (Q.comp P))
        (Omega.Exists fun x => Omega.And (Omega.Eq (P.act x) x) (Omega.Eq (Q.act x) x)))
      (Omega.Iff (Omega.Eq (P.comp Q) (Q.comp P))
        (∀ x, Omega.Iff (Omega.Exists fun y => Omega.Eq ((P.comp Q).act y) x)
          (Omega.And (Omega.Exists fun y => Omega.Eq (P.act y) x)
            (Omega.Exists fun y => Omega.Eq (Q.act y) x)))) :=
  Omega.And.intro (Word.comp_comm_iff idempotentP idempotentQ)
    (Word.comp_comm_iff_image idempotentP idempotentQ)

end D5.S3.Algebra.ThreeAxisWordImages
