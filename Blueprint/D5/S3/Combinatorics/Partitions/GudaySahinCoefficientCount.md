# Güday–Sahin's coefficient count

## Abstract

At cutoff six and sum nine, twenty-five distinct numerical products satisfy the residue exclusions. The proposed formula gives twenty-two.

**Definition 1.1 (Conjecture 2).**

$$\forall m \in \mathbb{N},\; \left(3 < m\right) \to \left(\forall a \in \operatorname{RealRows}\left(3\right),\; \operatorname{AdmissibleRows}\left(a, m\right) \to \left(\forall d \in \mathbb{N},\; \left(d \le 3 \cdot m\right) \to \left(\operatorname{Divides}\left(3, d\right) \to \left(\left|\operatorname{P}\left(m, d, a\right)\right| = \left|\operatorname{T}\left(m, d\right)\right| - \frac{\left|\operatorname{W}\left(m, d\right)\right|}{2}\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/GudaySahinCoefficientCount.claim` (`✓ std3`).

*Citation.* Emre Güday, Murat Sahin (2026). *Linear Recurrence Relations Satisfied by the General Conditional Sequences*. DOI: [10.5281/zenodo.18154045](https://doi.org/10.5281/zenodo.18154045). URL: <https://doi.org/10.5281/zenodo.18154045>.

*Commentary.*

For each natural cutoff m and sum d, let T(m,d) be the set of ordered triples (x,y,z) in {0,…,m}³ with x+y+z=d. The subset W(m,d) requires x≠y, x≠z and y≠z as integers. Their cardinalities are the source's w and w-star.

The admissible subset requires y mod 3 ≠ (x+1) mod 3 and z mod 3 ≠ (x+2) mod 3. These are the two exclusions in equation (13), with i chosen as the residue of x. P(m,d,a) is the image of this subset under the real multiplication map (x,y,z) ↦ a(0,x) a(1,y) a(2,z). Each distinct product occurs once in the image.

The period-three recurrence uses natural m>3, real coefficient rows a indexed by 0, 1 and 2, and a(i,m) nonzero for each row. The zero-lag coefficient a(i,0) is one. Only columns 0 through m are read. The sum d ranges over the multiples of three from zero through 3m. Cardinalities on both sides are interpreted in the reals, and division by two is exact. The source's alternative form uses the cardinality of T(m,d) outside W(m,d).

**Theorem 1.2 (Twenty-five products at cutoff six).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/GudaySahinCoefficientCount.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emre Güday, Murat Sahin (2026). *Linear Recurrence Relations Satisfied by the General Conditional Sequences*. DOI: [10.5281/zenodo.18154045](https://doi.org/10.5281/zenodo.18154045). URL: <https://doi.org/10.5281/zenodo.18154045>.

*Commentary.*

Take m=6 and d=9, with real coefficient rows obtained by casting the natural powers of 2, 3 and 5. The three zero powers are one and the three sixth powers are nonzero.

Finite enumeration gives 37 ordered triples of sum nine, 30 with pairwise distinct integer parts, and 25 distinct natural products from the admissible triples. Casting each natural product to the reals preserves products and is injective, so the numerical real image also has cardinality 25. The right-hand side is 37−30/2=22.

All six permutations of (0,3,6) have distinct integer parts and all three residues equal. They pass both exclusions. Counting just half of those six loses three admissible products. Example 4 displays the same 25 index triples in the formal coefficient of E³ before its padded columns 5 and 6 are set to zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/GudaySahinCoefficientCount.claim`
- Truth anchor: `D5/S3/Combinatorics/Partitions/GudaySahinCoefficientCount.result`
