# Dense moving-input convergence

## Abstract

Uniform boundedness and a dense family of moving input approximants imply pointwise convergence.

**Theorem 1.1 (Strong convergence from dense moving graph inputs).**

Lean statement: `D5/S3/HilbertOperators/DenseMovingInputConvergence.tendsto_of_dense_moving_inputs`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/DenseMovingInputConvergence.tendsto_of_dense_moving_inputs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a uniformly bounded family of continuous linear maps between normed spaces, suppose each input in a dense set admits approximating inputs along the filter whose images converge to the target image. The family then converges at every fixed input.

The operator norm bound first transfers image convergence from moving inputs to fixed inputs. Equicontinuity makes the convergence set closed, and density makes it the entire domain.

This is the bounded-map step of the graph-core strong-resolvent convergence argument.

## References

- Truth anchor: `D5/S3/HilbertOperators/DenseMovingInputConvergence.tendsto_of_dense_moving_inputs`
