# The exact kernels of S3 twist masks

## Abstract

Standard and permutation S3 characters have distinct exact kernels for all-power twist masks.

Let S be the permutation group of three letters. On the augmentation basis e0-e2, e1-e2, put A(s)[i,j] = [s(j)=i] - [s(2)=i], with i,j in Fin 2 embedded in Fin 3. Brackets denote the rational indicator. These matrices give the standard two-dimensional rational representation rho. Its character chi has values 2, 0, -1 at the identity, transpositions, and three-cycles. In particular, chi(s) is nonzero exactly when s has sign one.

**Definition 1.1 (The standard representation acts by the augmentation matrices).**

$$\forall s \in \operatorname{Perm}\left(\operatorname{Fin}\left(3\right)\right),\; \operatorname{rho}\left(s\right) = \operatorname{toLin}\left(\operatorname{A}\left(s\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/S3MaskCriterion.standardRepresentation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The underlying vector space is Fin 2 -> Q. The matrix multiplication law is checked for every pair of permutations, so rho is a representation by linear endomorphisms. The character is the trace of those endomorphisms.

**Definition 1.2 (The full permutation character restores the trivial summand).**

$$\forall s \in \operatorname{Perm}\left(\operatorname{Fin}\left(3\right)\right),\; \operatorname{b}\left(s\right) = 1 + \operatorname{chi}\left(s\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/S3MaskCriterion.permutationCharacter` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The character b counts the fixed letters and has values 3, 1, 0 on the identity, transpositions, and three-cycles. Its coefficients are nonnegative.

**Definition 1.3 (The standard character is the trace of the actual representation).**

$$\forall s \in \operatorname{Perm}\left(\operatorname{Fin}\left(3\right)\right),\; \operatorname{chi}\left(s\right) = \operatorname{trace}\left(\operatorname{rho}\left(s\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/S3MaskCriterion.standardCharacter` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The trace is the rational linear-map trace on Fin 2 -> Q. It is the fixed-point count of the three-letter action minus one.

**Theorem 1.4 (All-power cancellation is equivalent to a kernel inclusion).**

$$\forall G \in \operatorname{Group}\left(\right), A \in \operatorname{Monoid}\left(\right), pi \in \operatorname{Hom}\left(G, \operatorname{Perm}\left(\operatorname{Fin}\left(3\right)\right)\right), u \in \operatorname{Hom}\left(G, A\right), eta \in \operatorname{Hom}\left(G, \operatorname{Units}\left(\mathbb{Q}\right)\right),\; \left(\forall g \in G, m \in \mathbb{N},\; u\left(g\right)^{m} = 1 \Rightarrow \left(1 - \operatorname{val}\left(eta\left(g\right)\right)^{m}\right) \cdot \operatorname{chi}\left(pi\left(g\right)^{m}\right) = 0\right) \Leftrightarrow \operatorname{inf}\left(\operatorname{ker}\left(u\right), \operatorname{ker}\left(\operatorname{compose}\left(sign, pi\right)\right)\right) \subseteq \operatorname{ker}\left(eta\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Hecke/S3MaskCriterion.mask_vanishes_iff_kernel_inclusion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

G is an arbitrary group and A an arbitrary monoid; pi, u and eta are homomorphisms, with eta valued in the rational units. Every power m, including zero, is included. No surjectivity, finiteness, commutativity, or quadraticity assumption is needed. For necessity, take m=1 on the intersection of the two kernels and use the nonzero even-permutation trace. For sufficiency, apply the kernel inclusion to g^m; an odd permutation already has trace zero.

In a proposed nonabelian Dedekind or induced Hecke extension, u models the progression observation and eta the auxiliary twist. Choosing eta equal to sign composed with pi, embedded from integer units into rational units, satisfies the kernel inclusion for every u: the mask then erases the entire standard component at every power. The inspected Dirichlet prime-error term uses this shape of mask, 1-chiK. The present theorem is algebraic. A number-field realization, a Chebotarev argument, the analytic one-sided bound, and the theta-lift estimates remain separate obligations; no generalized Riemann hypothesis is asserted.

The standard character and Artin induction are classical. For the L-function interpretation see Kedlaya, Notes on analytic number theory, Chapter 22, https://kskedlaya.org/ant/chap-artin.html. The result here characterizes exactly the information lost by the specified mask.

**Theorem 1.5 (The full permutation mask is blind exactly on the observation kernel).**

$$\forall G \in \operatorname{Group}\left(\right), A \in \operatorname{Monoid}\left(\right), pi \in \operatorname{Hom}\left(G, \operatorname{Perm}\left(\operatorname{Fin}\left(3\right)\right)\right), u \in \operatorname{Hom}\left(G, A\right), eta \in \operatorname{Hom}\left(G, \operatorname{Units}\left(\mathbb{Q}\right)\right),\; \left(\forall g \in G, m \in \mathbb{N},\; u\left(g\right)^{m} = 1 \Rightarrow \left(1 - \operatorname{val}\left(eta\left(g\right)\right)^{m}\right) \cdot \operatorname{b}\left(pi\left(g\right)^{m}\right) = 0\right) \Leftrightarrow \operatorname{ker}\left(u\right) \subseteq \operatorname{ker}\left(eta\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Hecke/S3MaskCriterion.permutation_mask_vanishes_iff_kernel_inclusion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The groups, monoid and homomorphisms have the same scope as above. If pi(g) fixes a letter, its nonzero permutation character detects eta(g) at exponent one. Otherwise pi(g) is a three-cycle; exponent three has character 3 and forces eta(g)^3=1. Cubing is injective over Q, so eta(g)=1. Conversely, the kernel inclusion makes the twist mask zero whenever the observation of the power is one.

For a Galois realization, if the observation fixes a cyclotomic field C, the quadratic sign fixes K and eta fixes an auxiliary quadratic field M, the two subgroup inclusions correspond respectively to M contained in KC and M contained in C. This interpretation requires those field identifications. A surviving permutation mask can come entirely from the trivial summand while the standard summand is still erased. Detecting that standard summand therefore still requires excluding M contained in KC. Neither criterion supplies an analytic prime bound or a theta-lift estimate.

## References

- Truth anchor: `D5/S3/Zeros/Hecke/S3MaskCriterion.mask_vanishes_iff_kernel_inclusion`
- Truth anchor: `D5/S3/Zeros/Hecke/S3MaskCriterion.permutationCharacter`
- Truth anchor: `D5/S3/Zeros/Hecke/S3MaskCriterion.permutation_mask_vanishes_iff_kernel_inclusion`
- Truth anchor: `D5/S3/Zeros/Hecke/S3MaskCriterion.standardCharacter`
- Truth anchor: `D5/S3/Zeros/Hecke/S3MaskCriterion.standardRepresentation`
