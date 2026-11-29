# The fifth ordinary Casimir Gram at central charge 48

## Abstract

The fifth ordinary Casimir Gram at central charge 48

The scalar and Gram identity are due to lexa-ms, C48CasimirTrace.lean at 7f6ae0509112399e778a4d31e90b106e2aa3162d.

The calculation uses the weight-ten vacuum table and paired ordinary binomial moment from `D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram`.

**Definition 1.1 (The fifth crossing scalar).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.fifthCrossingScalar`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.fifthCrossingScalar` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The scalar is −p(p−4)(12859p³−144814p²+541669p−671754)/1440.

**Theorem 1.2 (Nonvanishing at integral weights at least five).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.fifthCrossingScalar_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.fifthCrossingScalar_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Writing p=5+n gives the cubic 12859n³+48071n²+57954n+23616, which is strictly positive for natural n. Both linear factors are nonzero.

**Theorem 1.3 (The fifth binomial combination of vacuum scalars).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.fifth_crossing_binomial`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.fifth_crossing_binomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vacuum scalars of weights five through ten with coefficients 1, 5, 10, 10, 5, 1 sum to the fifth scalar.

**Theorem 1.4 (The fifth ordinary Gram at every integral weight at least five).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.all_weight_ordinary_gram_drop_two`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.all_weight_ordinary_gram_drop_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume weight-ten Casimir vacuum membership and a primary basis of size 42,987,519. For a highest-weight input of grade and weight p≥5 and a highest-weight test vector, sum the paired lowering modes on the dual basis and basis over intermediate grades 3≤k≤p−2. At drop s=p−k use the sum of the coefficients choosing four from s+2 and s+1. This equals minus the fifth scalar times the external pairing.

**Theorem 1.5 (Projected lower products span the tested primary subspace).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.all_weight_lower_products_span_drop_two`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.all_weight_lower_products_span_drop_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the form restrict nondegenerately to a highest-weight subspace of grade and weight p≥5. Given a linear projection from grade p preserving the pairing against that subspace, the projected products of the weight-three basis with states of grades 3≤k≤p−2 span the subspace. The odd adjoint converts the fifth Gram to a weighted sum of these products, and division by the nonzero scalar recovers each primary.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.all_weight_lower_products_span_drop_two`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.all_weight_ordinary_gram_drop_two`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.fifthCrossingScalar`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.fifthCrossingScalar_ne_zero`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.fifth_crossing_binomial`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram](C48CasimirOrdinaryGram.md)
- Narrative reference: [D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram](C48CasimirOrdinaryGram.md)
