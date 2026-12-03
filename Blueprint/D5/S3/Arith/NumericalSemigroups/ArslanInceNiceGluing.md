# Gamma-rectangular Apéry sets under nice gluing

## Abstract

Nice gluing with the natural numbers preserves and reflects gamma-rectangularity.

Let F be a finite minimal generator family of a numerical semigroup T, with positive generators gᵢ and distinguished least generator m. For a semigroup U and its multiplicity d, the Apéry set Ap(U,d) consists of the elements of U outside d+U. A representation is a natural coefficient vector and its length is the sum of its coefficients. The exponent γᵢ is the largest h for which hgᵢ lies in the Apéry set and the pure vector heᵢ is the unique maximal-length representation. The box uses exponents at most γᵢ and fixes the multiplicity coordinate at zero. Rectangularity means equality between the image of this box and the Apéry set.

A witness w of Nice(F,p,q) consists of natural coefficients aᵢ with p = Σᵢ aᵢgᵢ, 0 < q ≤ Σᵢ aᵢ and gcd(p,q) = 1. Here Nat includes zero. The expression glued(gens(F),p,q) lists the scaled old generators and p. The gluing S = qT+pℕ₀ uses the minimal family (qgᵢ) together with p when q ≥ 2. When q = 1, p belongs to T and S uses the original family F.

Arslan and İnce ask in Question 2.7 whether this gluing preserves gamma-rectangularity when T already has that property. The forward implication from T to S answers their question for every finite minimal generator family. The theorem also proves the converse. The authors’ generator exclusions can be added without changing the conclusion.

**Theorem 1.1 (Nice gluing preserves and reflects gamma-rectangularity).**

$$\forall F \in \mathit{GeneratorFamily}, p \in \mathit{Nat}, q \in \mathit{Nat}, w \in \operatorname{Nice}\left(F, p, q\right),\; \operatorname{Ap}\left(\operatorname{generated}\left(\operatorname{glued}\left(\operatorname{gens}\left(F\right), p, q\right)\right), \operatorname{multiplicity}\left(\operatorname{gluingFamily}\left(F, w\right)\right)\right) = \operatorname{gammaBox}\left(\operatorname{gluingFamily}\left(F, w\right)\right) \Leftrightarrow \operatorname{gammaRectangular}\left(F\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/ArslanInceNiceGluing.question_2_7` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Feza Arslan and Özgür İnce (2025). *Complete intersection monomial curves and free resolutions*. DOI: [10.1080/00927872.2025.2583313](https://doi.org/10.1080/00927872.2025.2583313). URL: <https://arxiv.org/abs/2611.40032v1>.

*Commentary.*

For q ≥ 2, every value in S has a unique normal form qu+rp with u in T and 0 ≤ r < q. Translation by qm preserves r, so Apéry membership at qm corresponds to old Apéry membership at m. At a pure old multiple, coprimality forces the new coefficient of a competing vector to be kq. Expanding it replaces kq by ka and cannot decrease the length. If an old pure vector is uniquely maximal and k > 0, equality of lengths forces Σᵢ aᵢ = q, and equality of vectors forces all mass of a onto that old coordinate. Then p = qgᵢ contradicts coprimality. Lifting old vectors with new coefficient zero gives the reverse implication for old exponents.

The pure exponents for p are admissible exactly for h < q. Below q the normal-form component in T is zero and positivity gives a unique representation. At or above q, replacing q copies of p by the scaled witness gives a distinct vector of at least the same length. The Apéry set and the box image therefore decompose into the same q residue translates of their respective old sets. The forward implication follows by taking the union and the converse follows by taking r = 0. The case q = 1 gives the identity.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/ArslanInceNiceGluing.question_2_7`
