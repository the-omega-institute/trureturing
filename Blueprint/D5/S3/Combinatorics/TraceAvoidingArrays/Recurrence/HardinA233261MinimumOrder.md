# Minimum recurrence order for A233261

## Abstract

The least eventual recurrence order of the literal A233261 count.

**Theorem 1.1 (The least eventual order over the complex numbers).**

$$\operatorname{IsLeast}\left(\left\{r: \mathbb{N} \mid \exists c: \operatorname{Fin}\left(r\right) \Rightarrow \mathbb{C}, \exists N: \mathbb{N}, \forall n: \mathbb{N}, N \leq n \longrightarrow (\operatorname{a}\left(n+r\right): \mathbb{C})=\sum_{j \in \operatorname{Fin}\left(r\right)} \operatorname{c}\left(j\right)\cdot (\operatorname{a}\left(n+\operatorname{val}\left(j\right)\right): \mathbb{C})\right\}, 10\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA233261MinimumOrder.a233261_least_eventual_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin; OEIS Foundation Inc. (2013). *OEIS A233261: six-row antidiagonal complementary-pair arrays and an empirical recurrence*. URL: <https://oeis.org/A233261>.

*Commentary.*

Here a is the literal array count in HardinA233261Literal.a. OEIS A233261 revision 8 supplies the array definition and the ten-lag formula. HardinA233261Literal.result proves the formula from width 17 onward, which gives an order-ten recurrence with onset 7 in the displayed indexing.

The alternating colour permutation identifies the proper-label count with U6. The 122-state successor quotient gives the residues of the literal counts at widths 7 through 25 through HardinA233261Literal.counting_bridge. A right inverse modulo 101 certifies that the initial ten-by-ten Hankel determinant is nonzero over the integers and hence over the complex numbers.

Replacing the first Hankel column by the recurrence combination and cycling it to the end multiplies the determinant by −4759259971017064316928. Every Hankel block starting at width at least 7 therefore has independent columns. At any competing onset N, use the block starting at max(7,N). An order r below ten expresses its column r as a linear combination of the earlier columns. The empty combination covers order zero.

## References

- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA233261MinimumOrder.a233261_least_eventual_order`
- Dependency: [D5/S3/Combinatorics/TraceAvoidingArrays/HardinA233159RowCertificate](../HardinA233159RowCertificate.md)
- Dependency: [D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA233261Literal](HardinA233261Literal.md)
