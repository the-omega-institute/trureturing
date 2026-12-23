# Frobenius Support of Trace Evaluation Codes

## Abstract

Monomial orbits compute the image, fiber sizes and reflected dual of trace evaluation.

**Definition 1.1 (Last interpolation index).**

$$\forall F \in Type,\; \operatorname{last}\left(F\right) = \operatorname{card}\left(F\right) - 1$$

*Formalization.* `D5/S3/CharacterSums/TraceEvaluationCode.last` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The full-length polynomial evaluation space uses degrees from zero through this index.

**Definition 1.2 (Full-field interpolant).**

$$\forall F \in Type,\; \forall u \in F \to F,\; \operatorname{interpolate}\left(u\right) = \operatorname{lagrange}\left(F, u\right)$$

*Formalization.* `D5/S3/CharacterSums/TraceEvaluationCode.interpolate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use Lagrange interpolation at all elements of a finite field. The interpolant has degree less than the field cardinality.

**Definition 1.3 (Reduction of positive labels).**

$$\forall N \in \mathbb{N},\; \forall n \in \mathbb{N},\; (n = 0 \implies \operatorname{reduce}\left(N, n\right) = 0) \land (n \ne 0 \implies \operatorname{reduce}\left(N, n\right) = (\operatorname{mod}\left(n - 1, N\right) + 1))$$

*Formalization.* `D5/S3/CharacterSums/TraceEvaluationCode.reduceLabel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A positive exponent is reduced by subtracting one before taking the remainder, then adding one. This preserves evaluation at zero and keeps the constant and last labels distinct.

**Definition 1.4 (Frobenius exponent support).**

$$\forall K \in Type,\; \forall F \in Type,\; \forall r \in \mathbb{N},\; \operatorname{orbitLabels}\left(K, F, r\right) = \{\operatorname{reduce}\left(\operatorname{last}\left(F\right), e \cdot \operatorname{card}\left(K\right)^{i}\right) \mid (e \le r) \land (i < \operatorname{finrank}\left(K, F\right))\}$$

*Formalization.* `D5/S3/CharacterSums/TraceEvaluationCode.orbitLabels` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finite fields F over K, take exponents from zero through r and Frobenius iterates below the extension degree. The set contains the distinct reduced labels.

**Theorem 1.5 (All labels occur at the last cutoff).**

$$\forall K \in Type,\; \forall F \in Type,\; \operatorname{card}\left(\operatorname{orbitLabels}\left(K, F, \operatorname{last}\left(F\right)\right)\right) = \operatorname{card}\left(F\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/TraceEvaluationCode.orbitLabels_last_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every interpolation label is already an initial exponent at this cutoff. Reduction gives only interpolation labels.

**Definition 1.6 (Trace evaluation map).**

$$\forall K \in Type,\; \forall F \in Type,\; \forall r \in \mathbb{N},\; \forall P \in \operatorname{degreeLessThan}\left(F, (r + 1)\right),\; \forall x \in F,\; \operatorname{traceEval}\left(K, F, r, P, x\right) = \operatorname{trace}\left(K, F, \operatorname{eval}\left(P, x\right)\right)$$

*Formalization.* `D5/S3/CharacterSums/TraceEvaluationCode.traceEval` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The domain is the K-linear space of F-polynomials of degree strictly less than r+1. Send a polynomial to its evaluation word followed coordinatewise by the field trace.

**Definition 1.7 (Image of trace evaluation).**

$$\forall K \in Type,\; \forall F \in Type,\; \forall r \in \mathbb{N},\; \operatorname{traceCode}\left(K, F, r\right) = \operatorname{range}\left(\operatorname{traceEval}\left(K, F, r\right)\right)$$

*Formalization.* `D5/S3/CharacterSums/TraceEvaluationCode.traceCode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The image is a K-linear code with one coordinate for each element of F.

**Theorem 1.8 (Dimension of the trace code).**

$$\forall K \in Type,\; \forall F \in Type,\; \forall r \in \mathbb{N},\; \operatorname{finrank}\left(K, \operatorname{traceCode}\left(K, F, r\right)\right) = \operatorname{card}\left(\operatorname{orbitLabels}\left(K, F, r\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/TraceEvaluationCode.finrank_traceCode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After extending scalars to F, the image spans the reduced monomials indexed by the Frobenius support. Independence of distinct reduced monomials and scalar extension give the dimension over K.

**Theorem 1.9 (Image membership from exponent support).**

$$\forall K \in Type,\; \forall F \in Type,\; \forall r \in \mathbb{N},\; \forall u \in F \to K,\; u \in \operatorname{traceCode}\left(K, F, r\right) \iff \forall j \in \mathbb{N},\; \neg (j \in \operatorname{orbitLabels}\left(K, F, r\right)) \implies \operatorname{coeff}\left(\operatorname{interpolate}\left(\operatorname{embed}\left(K, F, u\right)\right), j\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/TraceEvaluationCode.mem_traceCode_iff_orbit_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over finite fields F over K with finite separable extension, embed the word in F and interpolate. The word belongs to the trace code exactly when each coefficient outside the selected support vanishes. Descent applies the trace after multiplication by a scalar of trace one.

**Theorem 1.10 (Polynomial lifts of a trace word).**

$$\forall K \in Type,\; \forall F \in Type,\; \forall r \in \mathbb{N},\; \forall u \in F \to K,\; u \in \operatorname{traceCode}\left(K, F, r\right) \implies \operatorname{card}\left(\{P \mid (P \in \operatorname{degreeLessThan}\left(F, (r + 1)\right)) \land (\operatorname{traceEval}\left(K, F, r, P\right) = u)\}\right) = \operatorname{card}\left(K\right)^{\operatorname{finrank}\left(K, F\right) \cdot (r + 1) - \operatorname{card}\left(\operatorname{orbitLabels}\left(K, F, r\right)\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/TraceEvaluationCode.card_traceEval_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An image word has a nonempty fiber. Translation identifies the fiber with the kernel of the trace evaluation map. Rank–nullity computes its dimension and hence its cardinality.

**Definition 1.11 (Trace-code orthogonality).**

$$\forall K \in Type,\; \forall F \in Type,\; \forall r \in \mathbb{N},\; \forall u \in F \to K,\; \operatorname{isTraceDual}\left(K, F, r, u\right) \iff \forall v \in F \to K,\; v \in \operatorname{traceCode}\left(K, F, r\right) \implies \operatorname{dot}\left(u, v\right) = 0$$

*Formalization.* `D5/S3/CharacterSums/TraceEvaluationCode.IsTraceDual` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Pair the word by the K-valued dot product with every word in the trace image.

**Definition 1.12 (Allowed reflected labels).**

$$\forall K \in Type,\; \forall F \in Type,\; \forall r \in \mathbb{N},\; \operatorname{dualLabels}\left(K, F, r\right) = \{j \mid (0 \le j) \land (j < \operatorname{last}\left(F\right)) \land (j = 0 \lor \neg (\operatorname{last}\left(F\right) - j \in \operatorname{orbitLabels}\left(K, F, r\right)))\}$$

*Formalization.* `D5/S3/CharacterSums/TraceEvaluationCode.dualOrbitLabels` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Philippe Delsarte (1975). *On Subfield Subcodes of Modified Reed-Solomon Codes (Corresp.)*. DOI: [10.1109/TIT.1975.1055439](https://doi.org/10.1109/TIT.1975.1055439).

*Commentary.*

Keep the constant and the interior labels whose reflections in the last index avoid the trace support.

**Theorem 1.13 (Dual membership at a proper cutoff).**

$$\forall K \in Type,\; \forall F \in Type,\; \forall r \in \mathbb{N},\; \forall u \in F \to K,\; r < \operatorname{last}\left(F\right) \implies \operatorname{isTraceDual}\left(K, F, r, u\right) \iff \forall j \in \mathbb{N},\; \neg (j \in \operatorname{dualLabels}\left(K, F, r\right)) \implies \operatorname{coeff}\left(\operatorname{interpolate}\left(\operatorname{embed}\left(K, F, u\right)\right), j\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/TraceEvaluationCode.isTraceDual_iff_orbit_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Philippe Delsarte (1975). *On Subfield Subcodes of Modified Reed-Solomon Codes (Corresp.)*. DOI: [10.1109/TIT.1975.1055439](https://doi.org/10.1109/TIT.1975.1055439).

*Commentary.*

At cutoffs below the last index, a moment pairs a reduced monomial with the coefficient at the reflected label. Taking the full Frobenius support gives the coefficient test for the dual. This is the evaluation-code instance of Delsarte trace and subfield-subcode duality.

**Theorem 1.14 (Zero dual at the last cutoff).**

$$\forall K \in Type,\; \forall F \in Type,\; \forall u \in F \to K,\; \operatorname{isTraceDual}\left(K, F, \operatorname{last}\left(F\right), u\right) \iff u = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/TraceEvaluationCode.isTraceDual_last` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Philippe Delsarte (1975). *On Subfield Subcodes of Modified Reed-Solomon Codes (Corresp.)*. DOI: [10.1109/TIT.1975.1055439](https://doi.org/10.1109/TIT.1975.1055439).

*Commentary.*

The last moment supplies the additional constraint on the constant coefficient. Together the moment constraints kill all coefficients of the interpolant.

## References

- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.IsTraceDual`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.card_traceEval_fiber`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.dualOrbitLabels`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.finrank_traceCode`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.interpolate`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.isTraceDual_iff_orbit_support`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.isTraceDual_last`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.last`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.mem_traceCode_iff_orbit_support`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.orbitLabels`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.orbitLabels_last_card`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.reduceLabel`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.traceCode`
- Truth anchor: `D5/S3/CharacterSums/TraceEvaluationCode.traceEval`
