# The Fibonacci fibre of Hida's additive Euclid code

## Abstract

The starting positions with Hida's positive Fibonacci code form a nondegenerate half-open segment.

For the Fibonacci code in Hida's §4, take the positive sequence 1, 1, 2, 3, 5, 8, and so on. With the standard Fibonacci numbers $F_{0} = 0$ and $F_{1} = 1$, the digit sequence a at zero-based index i has $a\left(i\right) = F_{i + 1}$. In Lean, the digit is Nat.fib applied to the index plus one. A starting pair belongs to the fibre if it starts an infinite grouped orbit satisfying `D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.Realizes` for this a.

Write t for the orbit coordinate at index five. For every real t in the closed box $[0, \frac{1}{5}]$, there is a unique tail with all coordinates in that box, $\left(z_{0}\right)\left(t\right) = t$, and the following recurrence for every natural j, with the denominator viewed as a real number.

$\left(z_{j + 1}\right)\left(t\right) = \frac{1 - \left(z_{j}\right)\left(t\right) + \left(z_{j + 2}\right)\left(t\right)}{F_{j + 6}}$

Put $u\left(t\right) = \left(z_{1}\right)\left(t\right)$. Inverting the first five branches gives the following starting pair.

$p\left(t\right) = (14 - 90 \cdot t + 17 \cdot u\left(t\right), 53 \cdot t - 7 - 10 \cdot u\left(t\right))$

The endpoint parameters are the unique roots in the box of $90 \cdot \alpha - 17 \cdot u\left(\alpha\right) = 13$ and $143 \cdot \beta - 27 \cdot u\left(\beta\right) = 21$, respectively. They satisfy $0 < \alpha < \frac{1}{6} < \beta < \frac{1}{5}$. The fibre consists of exactly the pairs obtained for t in $(\alpha, \beta]$.

**Theorem 1.1 (Exact half-open segment of Fibonacci starts).**

$$\forall q \in \mathbb{R} \times \mathbb{R},\; (\exists x \in \mathbb{N} \to \mathbb{R},\; (Realizes\left(a, x\right)) \land ((x\left(0\right), x\left(1\right)) = q)) \Leftrightarrow (\exists r \in \mathbb{R},\; (r \in (0, 1]) \land (q = (1 - r) \cdot p\left(\alpha\right) + r \cdot p\left(\beta\right)))$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Games/HidaFibonacciFibre.result` (`✓ std3`). ∎

*Resolves.* `Problems/hida-2026-additive-euclid-fibonacci-fibre` (proved) by `D5/S0/Certificates/Games/HidaFibonacciFibre.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hida-2026-additive-euclid-fibonacci-fibre","declaration_gid":"D5/S0/Certificates/Games/HidaFibonacciFibre.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Takanori Hida (2026). *An Additive Variant of the Game Euclid*. DOI: [10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166). URL: <https://math.colgate.edu/~integers/aag5/aag5.pdf>.

*Commentary.*

The endpoint $p\left(\alpha\right)$ is excluded because its first coordinate is one. The endpoint $p\left(\beta\right)$ is included and has equal positive coordinates. Its first coordinate is strictly smaller than that at the excluded endpoint. The affine combination in the formula is taken coordinatewise.

The inverse prefix and the ordering of a realizing orbit force its whole tail from index five into the closed box. For a fixed t the tail update fixes coordinate zero and uses the displayed recurrence at successor coordinates. The numerator ranges from four fifths to six fifths and the denominator is at least eight. The update preserves the box and contracts the uniform distance by a factor of at most one quarter. Uniqueness identifies every realizing tail with this fixed point. For two fixed tails, successor-coordinate differences are bounded by one quarter of their uniform distance, so that distance equals the difference in their zeroth coordinates in absolute value. Convex combinations of fixed tails solve the same equations at the corresponding combined parameters, so each tail coordinate and the starting pair depend affinely on t.

The first tail successor is positive and at most three twentieths. The inverse prefix satisfies the required initial ordering exactly when $13 < 90 \cdot t - 17 \cdot u\left(t\right)$ and $143 \cdot t - 27 \cdot u\left(t\right) \le 21$. Both affine expressions in t are strictly increasing because the absolute slope of u is at most one. The strict first bound enforces that the first coordinate is below one. The weak second bound permits equality of the two starting coordinates.

For every parameter between the roots with the stated endpoint convention, the inverse prefix joins the fixed tail with positive, strictly decreasing remainders. The tail bounds and Fibonacci growth give the strict decrease after the first tail successor. The recurrence and remainder bounds recover the prescribed integer ceiling at every step, so the reconstructed orbit realizes the entire code. Affine interpolation of the starting pair now gives exactly the segment in the formula.

## References

- Truth anchor: `D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.Realizes`
- Truth anchor: `D5/S0/Certificates/Games/HidaFibonacciFibre.result`
- Dependency: [D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation](HidaAdditiveEuclidSurjectivityRefutation.md)
