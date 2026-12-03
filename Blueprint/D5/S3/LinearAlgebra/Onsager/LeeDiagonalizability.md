# Diagonalizability of Lee's four Onsager families

## Abstract

All four families in Lee's Problem 11.1 act diagonalizably at every index.

**Theorem 1.1 (All four Onsager families act diagonalizably).**

Lean statement: `D5/S3/LinearAlgebra/Onsager/LeeDiagonalizability.source_families_act_diagonalizably`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Onsager/LeeDiagonalizability.source_families_act_diagonalizably` (`✓ std3`). ∎

*Resolves.* `Problems/lee-2026-onsager-diagonalizability` (proved) by `D5/S3/LinearAlgebra/Onsager/LeeDiagonalizability.source_families_act_diagonalizably`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lee-2026-onsager-diagonalizability","declaration_gid":"D5/S3/LinearAlgebra/Onsager/LeeDiagonalizability.source_families_act_diagonalizably","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jae-Ho Lee (2026). *Some attractive bases for the Onsager Lie algebra*. URL: <https://arxiv.org/html/2611.28581v1#S11.Thmdefinition1>.

*Commentary.*

Let V be a nonzero finite-dimensional irreducible Onsager module over an algebraically closed field of characteristic zero. For every natural k, the eigenspaces of each of A_k, B_k, ψ_(k+1) and its tilde partner span V.

The Lean statement takes modules over the generated Laurent matrix Lie algebra in (27). The paper's injective map from its presented algebra identifies it with this generated algebra. The four matrices in the conclusion are the images in Lemma 4.1, and Lean checks the identities from the recursions (11)–(14).

Reduce the three polynomial coefficients modulo a monic annihilator. Simultaneous evaluation at distinct regular roots is surjective. Two derived steps kill the exceptional fibers at plus and minus one. Coefficients then vanish at every root, so they lie in the nilradical even when roots repeat. Brackets multiply coefficient ideals, and the nilpotence of the nilradical makes the kernel solvable.

Lie's theorem and irreducibility make that kernel act by scalars. Subtracting the trace divided by the dimension makes the action descend to the regular quotient. There each family has semisimple adjoint action. Adjoint eigenvectors shift the eigenspaces of the module action, so their span is an invariant nonzero subspace. It equals V.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Onsager/LeeDiagonalizability.source_families_act_diagonalizably`
- Dependency: [D5/S3/LinearAlgebra/Onsager/PolynomialForm](PolynomialForm.md)
