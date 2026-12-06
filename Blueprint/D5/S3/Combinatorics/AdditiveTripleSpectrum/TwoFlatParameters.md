# The additive triple spectrum for exactly two affine flats

## Abstract

Feasible dimensions determine the two-flat additive triple spectrum.

Let V = (ZMod 3)ⁿ and N = 3ⁿ. This is the exactly two-component case of Johnson and Ravi’s Problem 7.6. The triple count uses ordered triples (a, x, y) in A × B × B with a + x = y. Entries may coincide, so if zero lies in A, every diagonal pair from B contributes.

**Theorem 1.1 (Direction and intersection dimensions that admit disjoint flats).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters.twoFlat_dimensions_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters.twoFlat_dimensions_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all natural numbers n, dU, dW and dI, there exist linear subspaces U and W of V and a vector b outside U + W with dim U = dU, dim W = dW and dim(U ∩ W) = dI if and only if dI ≤ min(dU, dW) and dU + dW − dI < n. Subtraction is in the natural numbers. The intersection bound makes the dimension difference exact.

For arbitrary offsets d and c, disjointness of d + U and c + W is equivalent to c − d lying outside U + W. The strict bound is necessary because dim(U + W) = dU + dW − dI and an outside vector requires a proper subspace. Conversely, write D = dU + dW − dI. Take U spanned by the coordinate vectors in [0, dU) and W by those in [dU − dI, D). Their overlap is [dU − dI, dU), and the coordinate vector at D separates the two flats. The criterion allows zero-dimensional directions and both endpoints of 0 ≤ dI ≤ min(dU, dW). It excludes all pairs when n = 0 and excludes dim(U + W) = n.

**Theorem 1.2 (Attainable counts from the five shift classes).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters.twoAffineFlats_tripleCount_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters.twoAffineFlats_tripleCount_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For all natural numbers n, s, t and k, there exist offsets d and c in V, linear subspaces U and W of V, and a finite set A of shifts with |A| = s, such that d + U and c + W are disjoint, their union B has |B| = t, and the ordered triple count is k, if and only if the following numerical conditions hold. Here k denotes the triple count.

There must exist natural numbers dU, dW and dI with dI ≤ min(dU, dW) and dU + dW − dI < n. Put p = 3^dU, q = 3^dW, r = 3^dI and h = 3^(dU + dW − dI). Require p + q = t. There must also exist a function m from Fin 5 to the natural numbers such that each m(i) is at most the capacity at index i, the sum of all five m(i) is s, and the sum of m(i) times its row weight over the five indices is k.

Translate B by −d and put b = c − d, S = U + W, and I = U ∩ W. The five rows partition V. The two cross cosets are disjoint from S and from each other in characteristic three, and each has h shifts. At a shift in a cross coset, the ordered pairs in its orientation form a translate of the diagonal copy of I, giving weight r. Translation preserves the weight at each shift.

$$
\begin{aligned}\text{Index}&\quad \text{Shifts}&\quad \text{Weight}&\quad \text{Capacity}\\0&\quad I&\quad p+q&\quad r\\1&\quad U\setminus W&\quad p&\quad p-r\\2&\quad W\setminus U&\quad q&\quad q-r\\3&\quad (b+S)\cup(-b+S)&\quad r&\quad 2h\\4&\quad V\setminus(U\cup W\cup(b+S)\cup(-b+S))&\quad 0&\quad N-(p+q-r+2h)\end{aligned}
$$

Each row counts distinct selected shifts. A row of capacity zero forces its selection count to be zero. Rows retain their separate indices when weights coincide, including equal direction sizes p = q and cross weight r equal to p or q. The last capacity uses natural subtraction and can be zero. The positive support has p + q − r + 2h shifts, which is at most N.

Any realizing pair of flats supplies the dimensions and the five selection counts. Conversely, feasible dimensions give coordinate directions and a separating offset. Take offsets 0 and b and choose exactly m(i) shifts from each row to obtain A.

Feasible t is at least two since both flats are nonempty. For feasible t, the empty shift set gives k = 0 at s = 0, and the full shift set gives k = t² at s = N. At s > N the choice of shifts is impossible. For any fixed feasible dimension triple, k = 0 occurs exactly when s fits in the last row.

## References

- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters.twoAffineFlats_tripleCount_iff`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters.twoFlat_dimensions_iff`
- Dependency: [D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats](TwoFlats.md)
