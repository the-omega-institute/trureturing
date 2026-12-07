# Marked quadratic Gauss responses

## Abstract

Finite quadratic Gauss responses distinguish normalized and absolute marked observations.

Let H be a finite abelian group and K a field of characteristic zero. A symmetric character pairing assigns an additive character B(a) to each a in H, with B(a)(x)=B(x)(a). Nondegeneracy means B(x) is nontrivial whenever x is nonzero. A quadratic phase q has nonzero values in K and satisfies q(x+y)=q(x)q(y)B(x)(y). Its absolute response is S_q(a)=sum_x q(x)B(a)(x), and its normalized response is S_q(a)/S_q(0).

**Theorem 1.1 (Translation of a quadratic response).**

Lean statement: `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.response_mul_phase`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.response_mul_phase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every background a, S_q(a)q(a)=S_q(0). Translation by a is a permutation of the finite sum. The quadratic law identifies its summand with the original summand multiplied by q(a). This identity does not require nondegeneracy.

**Theorem 1.2 (Nonvanishing under nondegeneracy).**

Lean statement: `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.response_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.response_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every S_q(a) is nonzero. Sum the marked responses over a and exchange the two finite sums. Character orthogonality leaves only x=0 and gives the cardinality of H. Characteristic zero makes that value nonzero. A zero baseline would, by the translation identity and q(a) nonzero, force all responses to vanish.

**Theorem 1.3 (Recovering the phase from a normalized response).**

Lean statement: `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.normalizedResponse_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.normalizedResponse_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized response at a equals q(a) inverse. Nonvanishing of the baseline justifies division, so the formula does not hide a zero-denominator convention.

**Theorem 1.4 (Exact normalized ambiguity on any probe set).**

Lean statement: `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.normalized_twist_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.normalized_twist_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an additive character chi, multiply q(x) by chi(x). The normalized responses of the two phases agree on a probe set P exactly when chi(a)=1 for every a in P. This includes empty P. The theorem concerns a character twist and does not assume that every character is represented by a prescribed polar parameter.

**Theorem 1.5 (Exact absolute ambiguity on any probe set).**

Lean statement: `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.absolute_twist_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.absolute_twist_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a polar twist q_t(x)=q(x)B(t)(x), equality of the absolute responses on P is equivalent to q(t)B(a)(t)=1 for every a in P. Translation gives the twisted response at a as the original response at a+t. Completing the square and nonvanishing prove both directions. The q(t) factor retains the baseline Gauss information that normalized response comparisons discard.

For a complex fourth-root phase arising from a Z/4 quadratic enhancement, the corresponding square-root normalization is a common nonzero factor and cancels in both ratios and equality comparisons. The present module does not construct that specialization, identify Pin-minus structures, compute a Brown bordism invariant, or assert a complex norm or eighth-root classification. Those statements need their own carrier and normalization bridges.

Debray and Gunningham, The Arf-Brown TQFT of Pin-minus surfaces, arXiv:1803.11183, section 3.1, gives the Z/4 enhancement torsor and normalized Gauss invariant background. The finite character interface here isolates the algebra needed for marked comparisons. Araki, Fukaya, Onogi and Yamaguchi, The Arf-Brown-Kervaire invariant on a lattice, arXiv:2512.11424v2, DOI 10.1103/wyp3-bptq, studies a Wilson-Dirac Pfaffian realization. Identifying those lattice ratios with these marked finite Gauss responses requires an additional theorem; general-surface numerical checks do not establish such an identification or a convergence theorem.

## References

- Truth anchor: `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.absolute_twist_iff`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.normalizedResponse_eq`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.normalized_twist_iff`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.response_mul_phase`
- Truth anchor: `D5/S3/Topology/QuadraticGauss/MarkedQuadraticGauss.response_ne_zero`
