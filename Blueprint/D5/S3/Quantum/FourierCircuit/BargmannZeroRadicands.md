# Born positivity and cyclic transport with vanishing unflipped imaginary coordinates

## Abstract

Born positivity and cyclic transport with vanishing unflipped imaginary coordinates.

**Theorem 1.1 (Positive normalized Born coordinates under cyclic closure).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.born_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.born_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For u,v,w in the complex numbers satisfying the plus closure u conj(v)+v conj(w)+w conj(u)=0, with each squared norm at most one and the sum of squared norms equal to 3/2, every squared norm is positive. The proof applies the existing AdjacentBalancedSpokes positivity lemma in each cyclic order. The resulting transport products are all nonzero.

**Theorem 1.2 (Full transport factors are nonzero even when their imaginary parts vanish).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.transport_factor_nonzero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.transport_factor_nonzero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same normalized plus-closure hypotheses imply d(u,v,w)≠0 and hold in each cyclic order.

**Theorem 1.3 (A nontrivial single conjugation cannot preserve the product).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.singleton_flip_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.singleton_flip_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three complex factors A,B,C, assume Im A≠0 and B,C≠0. Then A B C cannot equal conj(A) B C. The latter two factors may be real.

**Theorem 1.4 (A simultaneous double flip across the three cyclic sectors identifies the Born profiles).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.double_flip_equal_born`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.double_flip_equal_born` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two such normalized complex triples, form d(u,v,w)=(u conj(v)) conj(v conj(w)) and its two cyclic rotations. Its real part is H of the three squared norms and its imaginary part stays constant under cyclic rotation. If each product of the two corresponding factors and its own unchanged nonzero full factor e_s is invariant under conjugating the first two, and the second triple’s first transport factor has nonzero imaginary part (which persists in both cyclic rotations), then the two ordered squared-norm triples agree. The third factor may have zero imaginary part.

**Theorem 1.5 (All three even flip patterns cannot coexist throughout the cyclic coordinates).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.independent_even_flips_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.independent_even_flips_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use one positive normalized cyclic Born triple, its three fixed cyclic transport factors D, and two further arrays A and B. Every factor of D, A and B has a nonzero imaginary coordinate at every sector. If all three two-factor conjugations preserve the respective loop products at every cyclic coordinate, the real coordinates of D all vanish. Their sum equals minus one half the sum of pairwise Born products, which is strictly negative, giving a contradiction. The global square-class application still requires the sector-fixed group action and the identification of these algebraic factors with the physical transport loops.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.born_positive`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.double_flip_equal_born`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.independent_even_flips_impossible`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.singleton_flip_impossible`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.transport_factor_nonzero`
- Dependency: [D5/S3/Quantum/FourierCircuit/AdjacentBalancedSpokes](AdjacentBalancedSpokes.md)
- Dependency: [D5/S3/Quantum/FourierCircuit/BargmannSquareClassIsolation](BargmannSquareClassIsolation.md)
