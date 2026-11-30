# The binary Laplacian cofactor formula

## Abstract

Rank preservation under zero-sum deletion and the attained binary full-spark rank formula from a principal cofactor.

**Theorem 1.1 (Rank preservation after deleting a row and a column).**

$$\forall (K : Type), \forall (R : Type), \forall (C : Type), [\operatorname{Field}\left(K\right)], [\operatorname{Fintype}\left(R\right)], [\operatorname{Fintype}\left(C\right)], [\operatorname{DecidableEq}\left(C\right)], \forall (A : \operatorname{Matrix}\left(R, C, K\right)), \forall (r : R), \forall (c : C), (\forall (i : R), \operatorname{rowSum}\left(A, i\right) = 0) \Rightarrow \left((\forall (j : C), \operatorname{columnSum}\left(A, j\right) = 0) \Rightarrow \operatorname{rank}\left(\operatorname{deleteRowColumn}\left(A, r, c\right)\right) = \operatorname{rank}\left(A\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/FullSpark/BinaryLaplacianCofactor.rank_delete_row_column_of_sum_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a rectangular matrix over a field, with finite row and column types. If every row sum and every column sum is zero, delete any one row and any one column. The rank is preserved, even when a retained index type is empty. Here deleteRowColumn restricts the matrix to the two subtypes that exclude the chosen indices.

The deleted column is the negative sum of the retained columns. Multiplication by the matrix with these reconstruction coefficients recovers the original matrix. The product has rank at most that of the retained columns, and submatrix restriction gives the reverse inequality. Column sums still vanish after the column deletion, so transposition lets the same argument recover the row.

**Theorem 1.2 (A principal cofactor detects corank one).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \forall (v : V), \operatorname{det}\left(\operatorname{deleteRowColumn}\left(\operatorname{lapMatrix}\left(\operatorname{ZMod}\left(2\right), G\right), v, v\right)\right) \ne 0 \Leftrightarrow \operatorname{rank}\left(\operatorname{lapMatrix}\left(\operatorname{ZMod}\left(2\right), G\right)\right) = \operatorname{card}\left(V\right) - 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/FullSpark/BinaryLaplacianCofactor.binary_laplacian_cofactor_ne_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Mathlib's Laplacian annihilates the all-ones vector, and symmetry gives zero column sums. Deleting the row and column at any vertex therefore preserves rank. The resulting square matrix has order one less than the vertex count, and its determinant is nonzero exactly when it has full rank.

**Theorem 1.3 (Exact attained minimum from one cofactor).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \forall (v : V), \operatorname{minimumRank}\left(G, \operatorname{ZMod}\left(2\right)\right) = \operatorname{ite}\left(G = \operatorname{Bot.bot}, 0, \operatorname{ite}\left(G = \operatorname{Top.top}, 1, \operatorname{ite}\left(\operatorname{det}\left(\operatorname{deleteRowColumn}\left(\operatorname{lapMatrix}\left(\operatorname{ZMod}\left(2\right), G\right), v, v\right)\right) = 1, \operatorname{card}\left(V\right) - 1, \operatorname{card}\left(V\right)\right)\right)\right) \land \operatorname{IsLeast}\left(\operatorname{feasibleRanks}\left(G, \operatorname{ZMod}\left(2\right)\right), \operatorname{ite}\left(G = \operatorname{Bot.bot}, 0, \operatorname{ite}\left(G = \operatorname{Top.top}, 1, \operatorname{ite}\left(\operatorname{det}\left(\operatorname{deleteRowColumn}\left(\operatorname{lapMatrix}\left(\operatorname{ZMod}\left(2\right), G\right), v, v\right)\right) = 1, \operatorname{card}\left(V\right) - 1, \operatorname{card}\left(V\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/FullSpark/BinaryLaplacianCofactor.binary_minimum_rank_cofactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An edgeless graph has minimum rank zero. Every other complete graph has minimum rank one. For the remaining graphs, delete the row and column at any vertex and take the determinant over the binary field. Determinant one gives the vertex count minus one, and determinant zero gives the vertex count.

The sole nonzero element of the binary field is one. The cofactor criterion thus translates the Laplacian-rank test in the attained binary minimum-rank theorem. Each resulting rank is both feasible and least among feasible ranks.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BinaryLaplacianCofactor.binary_laplacian_cofactor_ne_zero_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BinaryLaplacianCofactor.binary_minimum_rank_cofactor`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BinaryLaplacianCofactor.rank_delete_row_column_of_sum_eq_zero`
- Dependency: [D5/S3/Combinatorics/Graph/FullSpark/BinaryMinimumRank](BinaryMinimumRank.md)
