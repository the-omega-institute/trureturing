using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgeBackwardDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgeBackward.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a field with a linear order, a slope whose backward reading, t / (lam (1 - t)) below 1 and lam (t - 1) otherwise, reaches 1 is a vertex of the edge subdivision; for a positive constant lam in a linearly ordered field, a slope is a vertex exactly when its backward reading reaches 1; a set closed under the backward step that misses 1 contains no vertex, and when lam^m (1 + lam^2) = 1 no point of the orbit 2, lam, u_0, ..., u_(m+1) with u_k (1 - lam) = lam^k (1 + lam) - lam is a vertex.",
        H("Reading the vertices of an edge backward"),
        Blocks(
            Paragraph(Text(
                "The vertices EdgeVertex lam of the edge subdivision (module EdgeSubdivision) are generated from the slope 1 by the left map t -> lam t / (1 + lam t) and the right map t -> 1 + t / lam. " +
                "A left child of a positive slope lies below 1 and a right child lies at or above 1, so for a positive constant each vertex other than the root has a unique parent, and a slope can be tested by reading it backward until it reaches 1. " +
                "This module states that test and uses it to exclude whole orbits from the vertices.")),
            Paragraph(Text(
                "Relation between the statements. The hitting criterion has no hypothesis on lam and holds in any field with a linear order, compatible with the operations or not. The characterization for 0 < lam has the hitting criterion as its reverse half; its forward half is the new content. " +
                "The invariant-set exclusion follows from the characterization and the closure of the set under iteration of the backward step, and is used by the cycle exclusion. " +
                "The cycle exclusion applies the invariant-set exclusion to the explicit orbit 2, lam, u_0, ..., u_(m+1), where u_k (1 - lam) = lam^k (1 + lam) - lam; this orbit is a cycle of length m + 3 through lam, entered from 2. Taking t = 2 gives the form in which the source states it: the slope 2 is not a vertex.")),
            Paragraph(Text(
                "Literature. The statements are derived in this repository (repo-derived); the source is a hand derivation in the books repository. " +
                "The backward reading is the greedy expansion along the two inverse branches. For lam = 1 the two maps are those of the Calkin-Wilf tree and the backward step is the parent map of that tree (library note Library/PrimeForms/calkinwilf2000recounting.md). " +
                "Searched scope: the parametrised Calkin-Wilf literature, namely Bates and Mansour, The q-Calkin-Wilf tree, J. Combin. Theory Ser. A 118 (2011) (abstract only); Mansour and Shattuck, Two further generalizations of the Calkin-Wilf tree, J. Combinatorics 2 (2011) 507-524 (Sections 1-2 read); Mansour and Shattuck, arXiv:1503.03949 (introduction read); " +
                "Han, Masuda, Singh and Thiel, The (u,v)-Calkin-Wilf forest, arXiv:1411.1747, and Orphans in forests of linear fractional transformations, arXiv:1503.05263; Nathanson, Free monoids and forests of rational numbers, arXiv:1406.2054, and A forest of linear fractional transformations, arXiv:1401.0012 (abstract only). " +
                "In this scope neither the characterization of the vertices by the backward reading for the pair t -> lam t / (1 + lam t), t -> 1 + t / lam with a real constant, nor the family lam^m (1 + lam^2) = 1, was found stated. Not finding a statement in the searched scope does not show that none exists; no novelty is claimed.")),
            Paragraph(Text(
                "Related work. The closest family is the (p, q)-Calkin-Wilf tree of Mansour and Shattuck (Definition 2.1 of the 2011 J. Combinatorics paper), with root 1/p and children x -> p x / (1 + p q x) and x -> q x + 1/p, where p and q are indeterminates or positive reals. " +
                "At p = 1/lam and q = lam its two maps are conjugate to the two maps of this module by the Moebius map M(x) = (x + s) / (s x + 1) with s = (lam - 1) / lam; M(1) = 1, but M sends their root lam to (lam^2 + lam - 1) / lam^2, which is 1 only for lam = 1, so the vertex set here is the image of the orbit of a different seed " +
                "(exact symbolic computation, not compiled in this repository). " +
                "The (u, v) families with integer parameters have a parabolic first map and are not Moebius-conjugate to this pair for lam != 1: the invariant tr^2 / det of the left map is (lam + 1)^2 / lam, which equals 4 only for lam = 1 (exact computation, not compiled in this repository).")),
            Describe.Lean(
                DescribeId.Create("edge-back"),
                DeclarationHandle.Create(Module + "edgeBack"),
                H("The backward step"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a constant lam and a slope t in a field F with a linear order, edgeBack lam t is t / (lam (1 - t)) when t < 1 and lam (t - 1) otherwise. " +
                    "The order only selects the branch; it need not be compatible with the field operations. The first branch inverts the left map and the second inverts the right map. Division follows the field convention x / 0 = 0. " +
                    "After reaching 1 the reading continues 1 -> 0 -> 0, since edgeBack lam 1 = lam (1 - 1) = 0 and edgeBack lam 0 = 0 / lam = 0; so reaching 1 is a hitting condition on the orbit, not a statement about where it ends. In a linearly ordered field the reading passes through 1 at most once, since after 1 it stays at 0 and 0 != 1 (hand derivation)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("edge-back-hits-vertex"),
                DeclarationHandle.Create(Module + "edgeVertex_of_iterate_edgeBack"),
                H("Reaching 1 certifies a vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every constant lam, every slope t and every n, if the n-th iterate of edgeBack lam at t equals 1, then t is a vertex. There is no hypothesis on lam, and the order need not be compatible with the field operations: the proof uses only that t < 1 implies t != 1, the case split lam = 0 or lam != 0, and 0 != 1 in a field.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Induction on n. For n = 0 the slope is 1, the root. For the step, if lam = 0 the backward step is constantly 0, which is fixed, so the iterate is 0 and the premise fails. " +
                        "If lam != 0 and t < 1, then t is the image of s = t / (lam (1 - t)) under the left map: lam s / (1 + lam s) = t. Otherwise t is the image of lam (t - 1) under the right map: 1 + lam (t - 1) / lam = t. " +
                        "In both cases the induction hypothesis makes the preimage a vertex.")),
                    Paragraph(Text(
                        "Registration. The registration reads the target value 1 of the iterate in the hypothesis. The rejected target 0 fails: for lam = 1, t = 0 and n = 0 the premise holds, while 0 is not a vertex because vertices of a positive constant are positive (compiled in the registration of this theorem)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-back-characterization"),
                DeclarationHandle.Create(Module + "edgeVertex_iff_exists_iterate"),
                H("For a positive constant the backward reading characterizes the vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0 < lam. For every slope t, t is a vertex if and only if some iterate of edgeBack lam at t equals 1. " +
                        "The statement holds for every t, not only positive ones: for t <= 0 both sides are false, since vertices of a positive constant are positive and for t <= 0 the backward step t / (lam (1 - t)) is again at most 0, so 1 is never reached (hand derivation; the theorem covers this case).")),
                    Paragraph(Text(
                        "Proof (compiled in this module). The reverse half is the hitting criterion. For the forward half, induction on the vertex: on positive slopes the backward step inverts both maps, edgeBack lam (lam t / (1 + lam t)) = t and edgeBack lam (1 + t / lam) = t, " +
                        "because a left child of a positive slope lies below 1 and a right child does not. Positivity of the vertices is the frozen lemma pos_of_edgeVertex of EdgeSubdivision.")),
                    Paragraph(Text(
                        "Necessity of 0 < lam. The forward half uses the compatibility of the order with the field operations through the positivity of the vertices (pos_of_edgeVertex), and so do the invariant-set and cycle exclusions. The forward half fails without 0 < lam. For lam = 0 the slope 0 is a vertex, the left child 0 * 1 / (1 + 0 * 1) of the root, while the backward reading stays at 0 (compiled in the registration of this theorem). " +
                        "For lam = -1 the slope 0 is a vertex, the left child -1 / 0 = 0 of the root under the field convention, and the backward reading stays at 0 (exact computation, not compiled in this repository). " +
                        "For every lam < -1 the vertex 1 + 1 / lam lies in (0, 1); the backward step sends (0, 1) into the negative slopes and the negative slopes into (0, 1 / |lam|), a subset of (0, 1), so the reading never reaches 1 (hand derivation, not compiled in this repository). " +
                        "For -1 < lam < 0 it is not determined whether the forward half holds for any constant. Individual vertices do read back: for lam = -1/2 the vertex 1 + 1 / lam = -1 goes to -1 / ((-1/2) * 2) = 1 in one step (exact computation, not compiled in this repository)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-back-invariant-set"),
                DeclarationHandle.Create(Module + "not_edgeVertex_of_invariant"),
                H("A set closed under the backward step that misses 1 contains no vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0 < lam and let S be a set of slopes with edgeBack lam t in S for every t in S, and 1 not in S. Then no element of S is a vertex.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). By the characterization a vertex t has an iterate equal to 1; the set S is closed under every iterate of the backward step (Set.MapsTo.iterate of Mathlib), so that iterate lies in S, contradicting 1 not in S.")),
                    Paragraph(Text(
                        "Necessity of 0 < lam, by the same three examples: for lam = 0 the set {0} (compiled in the registration of this theorem); for lam = -1 the set {0} (exact computation, not compiled in this repository); " +
                        "for lam < -1 the set of negative slopes together with (0, 1), which contains the vertex 1 + 1 / lam (hand derivation, not compiled in this repository).")),
                    Paragraph(Text(
                        "Strength of the hypothesis (hand derivation). Since edgeBack lam 1 = 0, a set closed under the backward step that misses 0 also misses 1. " +
                        "So the variant with the hypothesis 0 not in S is the weaker theorem, and 1 not in S is the weaker hypothesis of the two."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-back-cycle"),
                DeclarationHandle.Create(Module + "not_edgeVertex_of_cycle"),
                H("The orbit of the slope 2 when lam^m (1 + lam^2) = 1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0 < lam and m a natural number with lam^m (1 + lam^2) = 1. Then no slope t with t = 2, t = lam, or t (1 - lam) = lam^k (1 + lam) - lam for some k <= m + 1 is a vertex. " +
                        "For m = 0 the relation forces lam = 0, so the statement is vacuous there; no hypothesis 1 <= m is added.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). The relation gives lam < 1. Let S be the set of the slopes in the statement; with u_k (1 - lam) = lam^k (1 + lam) - lam it is {2, lam, u_0, ..., u_(m+1)}. " +
                        "The invariant-set exclusion applies once S is closed under the backward step and misses 1. Closure, point by point: 2 -> lam; lam -> lam / (lam (1 - lam)) = u_0; " +
                        "for k <= m, u_k > 1, which is equivalent to lam^k (1 + lam) > 1 and follows from lam^m (1 + lam) > lam^m (1 + lam^2) = 1, and then u_k -> lam (u_k - 1) = u_(k+1); " +
                        "finally u_(m+1) (1 + lam^2) = lam^2, so u_(m+1) < 1 and u_(m+1) -> lam. The same inequalities show that 1 is not in S.")),
                    Paragraph(Text(
                        "Necessity of 0 < lam. It cannot be dropped altogether: lam = 0 and m = 0 satisfy the relation 0^0 (1 + 0^2) = 1, and t = lam = 0 is a vertex (compiled in the registration of this theorem). " +
                        "For negative roots of the relation (for even m, -lam is a root together with lam) the backward reading follows the other branch, and whether the conclusion holds is not determined.")),
                    Paragraph(Text(
                        "The first members of the family (hand derivation). For m = 1 the constant is the real root of x^3 + x - 1, an algebraic integer in (0, 1); for m = 4 it is the positive root of x^6 + x^4 - 1; " +
                        "for m = 5 it is the positive root of x^5 + x^4 + x^3 - x - 1, a factor of x^7 + x^5 - 1 = (x^2 - x + 1)(x^5 + x^4 + x^3 - x - 1). " +
                        "The relation has no positive rational solution: for lam = a / b in lowest terms it reads a^m (a^2 + b^2) = b^(m + 2), so a divides b^(m + 2) and a = 1, and then b^2 (b^m - 1) = 1, which has no solution. " +
                        "So the theorem has no instance over the rationals."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the hitting criterion, the characterization and the cycle exclusion carry new content; the two private inversion lemmas for the left and right maps are consumed by the characterization. " +
                "The invariant-set exclusion is, given the characterization, its forward half combined with Set.MapsTo.iterate of Mathlib, and it is consumed by the cycle exclusion.")))));
}
