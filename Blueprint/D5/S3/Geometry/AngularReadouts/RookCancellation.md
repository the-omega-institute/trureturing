# Cancelling incomplete matchings with private row signs

## Abstract

How can a sum over partial assignments of rows to columns retain exactly the permutation terms?

**Theorem 1.1 (The signed sum over partial injections equals the permanent).**

$$\begin{aligned}&\forall (u: \operatorname{Universe})\,(n: \mathbb{N})\,(R: \operatorname{Type}_{u})\,[\operatorname{CommRing}\left(R\right)]\,(A: \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), R\right)),\\&\quad\sum_{f: \operatorname{Partial}\left(n\right)} w_{A}\left(f\right) \cdot \left(\sum_{b: \operatorname{Missing}\left(f\right) \to \operatorname{Bool}} s_{R}\left(f, b\right)\right) = \operatorname{per}\left(A\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/RookCancellation.cancellation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Irénée Briquel, Pascal Koiran (2009). *A Dichotomy Theorem for Polynomial Evaluation*. DOI: [10.1007/978-3-642-03816-7_17](https://doi.org/10.1007/978-3-642-03816-7_17). URL: <https://perso.ens-lyon.fr/pascal.koiran/Publis/mfcs09.dichotomy_theorem.pdf>.

*Commentary.*

The universe level u is arbitrary. Fin(n) consists of the indices from 0 to n−1 and indexes both rows and columns of A. Partial(n) consists of maps from Fin(n) to Option(Fin(n)) whose assigned columns are distinct. A row maps to none or to some(j) for its chosen column j. Missing(f) consists exactly of the rows mapped to none.

The weight w_A(f) is the product in R over all rows i, using A(i,j) when row i is assigned to column j and 1 when it is unassigned. For each Boolean function b on Missing(f), the sign s_R(f,b) is the product in R over those missing rows i, with factor −1 if b(i) is true and 1 if it is false. On the right, per(A) sums over all permutations σ of Fin(n), with the product of A(σ(j),j) over columns j for each σ.

For fixed f, the independent Boolean choices contribute a factor 1+(−1)=0 for each missing row. When every row is assigned, the unique function on the empty set contributes the empty product 1. A total injection on Fin(n) is bijective. Writing it as the inverse of σ gives exactly the column-indexed product in the permanent. This includes n=0, with one empty bijection of weight 1.

Briquel and Koiran define the partial permanent and cite the projection that Bürgisser credits to Jerrum, using private edges of weight −1 on both sides of the bipartite graph. The identity here is the repository's row-only adaptation over arbitrary commutative rings. In the three-literal CNF witness construction, each row has one private Boolean marker that can be true only when the row is unassigned. Substituting −1 for every marker realizes the inner sign sum.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/RookCancellation.cancellation`
