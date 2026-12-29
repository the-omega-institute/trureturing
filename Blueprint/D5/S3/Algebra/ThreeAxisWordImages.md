# Images of words on three axes over the field with four elements

## Abstract

On three axes over the field with four elements the idempotent words correspond to the sets with prescribed values on some axes, every word has the image of an idempotent word, and idempotent words commute exactly when they fix a common vector.

A vector has three coordinates in the field with four elements. A word P is a pair (a, b) of vectors and acts by act(P, x) = ax + b, computed on each axis. The product of (a, b) and (c, d) is (ac, ad + b), and a word is idempotent when P · P = P. The image im(P) is the set of all values of P.

For a function J from the three axes to the Booleans and a vector c, flat(J, c) is the set of all vectors x with xᵢ = cᵢ on every axis i for which J(i) is true.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Idempotent words correspond to flats).**

$$\left({(\forall P, P \cdot P = P \Rightarrow {(\exists J, c, \operatorname{im}\left(P\right) = \operatorname{flat}\left(J, c\right))})} \land {(\forall P, Q, \left(\left(P \cdot P = P \land Q \cdot Q = Q\right) \land \operatorname{im}\left(P\right) = \operatorname{im}\left(Q\right)\right) \Rightarrow P = Q)}\right) \land {(\forall J, c, {(\exists P, P \cdot P = P \land \operatorname{im}\left(P\right) = \operatorname{flat}\left(J, c\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/ThreeAxisWordImages.idempotent_images_are_flats` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every flat is the image of exactly one idempotent word.

The clauses are Omega.ClosedWord.Word.image_eq_flat, eq_of_image_eq and exists_unique_image_eq_flat.

**Theorem 1.2 (Every image is the image of an idempotent word).**

$${(\forall P, {(\exists E, E \cdot E = E \land \operatorname{im}\left(E\right) = \operatorname{im}\left(P\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/ThreeAxisWordImages.every_image_is_idempotent_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The word P need not be idempotent.

This is Omega.ClosedWord.Word.exists_idempotent_image.

**Theorem 1.3 (When idempotent words commute).**

$${(\forall P, Q, \left(P \cdot P = P \land Q \cdot Q = Q\right) \Rightarrow \left(\left(P \cdot Q = Q \cdot P \Leftrightarrow {(\exists x, \operatorname{act}\left(P, x\right) = x \land \operatorname{act}\left(Q, x\right) = x)}\right) \land \left(P \cdot Q = Q \cdot P \Leftrightarrow \operatorname{im}\left(P \cdot Q\right) = \operatorname{intersection}\left(\operatorname{im}\left(P\right), \operatorname{im}\left(Q\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/ThreeAxisWordImages.idempotent_words_commute_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two idempotent words that prescribe different values on one axis do not commute.

The clauses are Omega.ClosedWord.Word.comp_comm_iff and comp_comm_iff_image.

## References

- Truth anchor: `D5/S3/Algebra/ThreeAxisWordImages.every_image_is_idempotent_image`
- Truth anchor: `D5/S3/Algebra/ThreeAxisWordImages.idempotent_images_are_flats`
- Truth anchor: `D5/S3/Algebra/ThreeAxisWordImages.idempotent_words_commute_iff`
