# Infinite log-concavity of necklace coefficients

## Abstract

Exactly the necklace rows of indices one and three are infinitely log-concave among positive indices.

**Definition 1.1 (The necklace polynomial).**

$$N_{t}(X) = \frac{(1+X)^{t}+(1+X^{2})^{\left\lfloor\frac{t}{2}\right\rfloor}(1+X)^{t \operatorname{mod} 2}}{2}$$

*Formalization.* `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.necklace` (`✓ std3`).

*Citation.* Tewodros Amdeberhan, Mahir Bilen Can, Victor H. Moll (2011). *Broken Bracelets, Molien Series, Paraffin Wax, and an Elliptic Curve of Conductor 48*. DOI: [10.1137/110819925](https://doi.org/10.1137/110819925). URL: <https://arxiv.org/abs/1106.4693v1>.

*Commentary.*

Equation (3.2) on printed page 10 of arXiv:1106.4693v1 defines the polynomial over the rationals. The exponent t/2 is the natural quotient and t % 2 is the remainder.

**Definition 1.2 (The coefficient row).**

$$0 \leq i \implies \left(a_{t}\right)_{i} = [X^{i}]N_{t}(X),\quad i < 0 \implies \left(a_{t}\right)_{i} = 0$$

*Formalization.* `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.row` (`✓ std3`).

*Citation.* Tewodros Amdeberhan, Mahir Bilen Can, Victor H. Moll (2011). *Broken Bracelets, Molien Series, Paraffin Wax, and an Elliptic Curve of Conductor 48*. DOI: [10.1137/110819925](https://doi.org/10.1137/110819925). URL: <https://arxiv.org/abs/1106.4693v1>.

*Commentary.*

The coefficient at each integer index in the range zero through t comes from the polynomial. All other entries are zero.

**Definition 1.3 (The log-concavity operator).**

$$(L(a))_{i} = \left(a_{i}\right)^{2}-a_{i-1}a_{i+1}$$

*Formalization.* `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.L` (`✓ std3`).

*Citation.* Tewodros Amdeberhan, Mahir Bilen Can, Victor H. Moll (2011). *Broken Bracelets, Molien Series, Paraffin Wax, and an Elliptic Curve of Conductor 48*. DOI: [10.1137/110819925](https://doi.org/10.1137/110819925). URL: <https://arxiv.org/abs/1106.4693v1>.

*Commentary.*

Problem 3.6 on printed pages 11 and 12 applies this formula to a nonnegative sequence. The same formula on rational sequences defines the iterates, which preserve the zero extension.

**Definition 1.4 (Infinite log-concavity).**

$$\operatorname{InfinitelyLogConcave}(a) \iff (\forall j \in \mathbb{N}, \forall i \in \mathbb{Z}, 0 \leq (L^{j}(a))_{i})$$

*Formalization.* `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.InfinitelyLogConcave` (`✓ std3`).

*Citation.* Tewodros Amdeberhan, Mahir Bilen Can, Victor H. Moll (2011). *Broken Bracelets, Molien Series, Paraffin Wax, and an Elliptic Curve of Conductor 48*. DOI: [10.1137/110819925](https://doi.org/10.1137/110819925). URL: <https://arxiv.org/abs/1106.4693v1>.

*Commentary.*

Every entry is nonnegative at every iterate, including the original row at iteration zero.

**Definition 1.5 (The assertion in Problem 3.6).**

$$claim \iff (\forall t \in \mathbb{N}, \forall j \in \mathbb{N}, \forall i \in \mathbb{Z}, 0 < t \land 0 \leq i \leq t \longrightarrow 0 \leq (L^{j}(a_{t}))_{i})$$

*Formalization.* `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.claim` (`✓ std3`).

*Citation.* Tewodros Amdeberhan, Mahir Bilen Can, Victor H. Moll (2011). *Broken Bracelets, Molien Series, Paraffin Wax, and an Elliptic Curve of Conductor 48*. DOI: [10.1137/110819925](https://doi.org/10.1137/110819925). URL: <https://arxiv.org/abs/1106.4693v1>.

*Commentary.*

For every positive t and every iterate, all coefficients at indices zero through t are nonnegative. Preservation of the zero extension makes this equivalent to testing all integer indices.

**Theorem 1.6 (Failure at the second iteration).**

$$\neg (\forall t \in \mathbb{N}, \forall j \in \mathbb{N}, \forall i \in \mathbb{Z}, 0 < t \land 0 \leq i \leq t \longrightarrow 0 \leq (L^{j}(a_{t}))_{i})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.result` (`✓ std3`). ∎

*Resolves.* `Problems/amdeberhan-can-moll-2011-problem-3-6` (refuted) by `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"amdeberhan-can-moll-2011-problem-3-6","declaration_gid":"D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tewodros Amdeberhan, Mahir Bilen Can, Victor H. Moll (2011). *Broken Bracelets, Molien Series, Paraffin Wax, and an Elliptic Curve of Conductor 48*. DOI: [10.1137/110819925](https://doi.org/10.1137/110819925). URL: <https://arxiv.org/abs/1106.4693v1>.

*Commentary.*

For the row of index two, the initial entries (1, 1, 1) become (1, 0, 1) and then (1, −1, 1). For every positive even index and every odd index at least five, the first four coefficients give a strictly negative entry at index one after two iterations. The rows (1, 1) and (1, 2, 2, 1), of indices one and three, are nonnegative fixed points.

For an even index 2m with m at least one, the entry at index one of the first iterate is zero and the entry at index two is positive. For an odd index 2m + 1 with m at least two, multiplication by 1 + X relates the polynomial to the preceding even row. The resulting second iterate at index one has the sign of 3 + 4m − 3m² − m³, which is negative.

## References

- Truth anchor: `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.InfinitelyLogConcave`
- Truth anchor: `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.L`
- Truth anchor: `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.claim`
- Truth anchor: `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.necklace`
- Truth anchor: `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.result`
- Truth anchor: `D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.row`
