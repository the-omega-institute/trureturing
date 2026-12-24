using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgeBackwardDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgeBackward.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a field with a linear order, a slope whose backward reading, t / (lam (1 - t)) " +
        "below 1 and lam (t - 1) otherwise, reaches a vertex is a vertex when the reached value " +
        "is 1 or lam is nonzero; for a positive constant lam in a linearly ordered field, a " +
        "slope is a vertex exactly when its backward reading reaches 1, and exactly when its " +
        "n-th reading is a vertex or is 0 after an earlier reading 1; a set closed under the " +
        "backward step that misses 1 contains no vertex, and when lam^m (1 + lam^2) = 1 no " +
        "slope whose backward reading reaches 2, lam or some u_k, with k unbounded and u_k (1 " +
        "- lam) = lam^k (1 + lam) - lam, is a vertex.",
        H("Reading the vertices of an edge backward"),
        Blocks(
            Paragraph(Text(
                "The vertices EdgeVertex lam of the edge subdivision (module EdgeSubdivision) " +
                "are generated from the slope 1 by the left map t -> lam t / (1 + lam t) and the " +
                "right map t -> 1 + t / lam. " +
                "A left child of a positive slope lies below 1 and a right child lies at or " +
                "above 1, so for a positive constant each vertex other than the root has a " +
                "unique parent, and a slope can be tested by reading it backward until it " +
                "reaches 1 (hand derivation; the compiled statement is the characterization " +
                "below: for a positive constant a slope is a vertex exactly when its backward " +
                "reading reaches 1). " +
                "This module states that test and uses it to exclude from the vertices every " +
                "slope whose backward reading enters an explicit set.")),
            Paragraph(Text(
                "Relation between the statements. The hitting criterion holds in any field with " +
                "a linear order, compatible with the operations or not, and has two branches: a " +
                "slope whose backward reading reaches 1 is a vertex for every lam, and for lam " +
                "!= 0 a slope whose backward reading reaches any vertex is a vertex. " +
                "The characterization for 0 < lam has the first branch as its reverse half; its " +
                "forward half is the new content. " +
                "The invariant-set exclusion follows from the characterization and the closure " +
                "of the set under iteration of the backward step; it is a helper whose consumer " +
                "is the private core lemma of the cycle exclusion. " +
                "The test at any step combines the characterization with the hitting criterion: " +
                "for 0 < lam a slope is a vertex exactly when its n-th reading is a vertex, or " +
                "that reading is 0 and an earlier reading is 1. " +
                "The core lemma applies the invariant-set exclusion to the set 2, lam, u_0, ..., " +
                "u_(m+1), where u_k (1 - lam) = lam^k (1 + lam) - lam: the backward step sends 2 " +
                "to lam, lam to u_0, u_k to u_(k+1) for k <= m and u_(m+1) to lam, and 1 is not " +
                "in the set. " +
                "The cycle exclusion extends this to every slope whose backward reading reaches " +
                "the set or one of the values u_k with k >= m + 2, which are negative; its proof " +
                "tests the n-th reading with the test at any step. Taking n " +
                "= 0 and t = 2 gives the form in which the source states it: the slope 2 is not " +
                "a vertex.")),
            Paragraph(Text(
                "Literature. The statements are derived in this repository (repo-derived); the " +
                "source is a hand derivation in the books repository. " +
                "The backward reading is the greedy expansion along the two inverse branches. " +
                "For lam = 1 the two maps are those of the Calkin-Wilf tree, and the backward " +
                "step takes the unique parent, by the exactly-once statement of the library note " +
                "Library/PrimeForms/calkinwilf2000recounting.md (original text not consulted; " +
                "the statement is the library note's). " +
                "Searched scope, with the extent read for each work: Bates and Mansour, The " +
                "q-Calkin-Wilf tree, J. Combin. Theory Ser. A 118 (2011): abstract and search " +
                "snippets only. " +
                "Mansour and Shattuck, Two further generalizations of the Calkin-Wilf tree, J. " +
                "Combinatorics 2 (2011) 507-524: the Introduction, Section 2 (Definition 2.1, " +
                "Theorem 2.9 with its proof and the remark after it) and the start of Section 3. " +
                "Mansour and Shattuck, Generalized q-Calkin-Wilf trees and c-hyper m-expansions " +
                "of integers, arXiv:1503.03949: abstract and introduction. " +
                "Han, Masuda, Singh and Thiel, The (u,v)-Calkin-Wilf forest, arXiv:1411.1747: " +
                "the full HTML text, read through a summary by a fetch tool. " +
                "Han et al., Orphans in forests of linear fractional transformations, " +
                "arXiv:1503.05263: the HTML text, read through a summary by a fetch tool. " +
                "Nathanson, Free monoids and forests of rational numbers, arXiv:1406.2054: the " +
                "full HTML text, read through a summary by a fetch tool, with Theorem 1 and " +
                "Section 4 read verbatim. " +
                "Nathanson, A forest of linear fractional transformations, arXiv:1401.0012: " +
                "abstract only. McConville, Propp and Sagan, Hyperbinary partitions and " +
                "q-deformed rationals, arXiv:2508.20026: abstract only. " +
                "Within the extent read, this scope states neither the characterization of the " +
                "vertices by the backward reading for the pair t -> lam t / (1 + lam t), t -> 1 " +
                "+ t / lam with a real constant, nor the family lam^m (1 + lam^2) = 1. Not " +
                "finding a statement in the searched scope does not show that none exists; no " +
                "novelty is claimed.")),
            Paragraph(Text(
                "Related work. The closest family is the (p, q)-Calkin-Wilf tree of Mansour and " +
                "Shattuck (Definition 2.1 of the 2011 J. Combinatorics paper), with root 1/p and " +
                "children x -> p x / (1 + p q x) and x -> q x + 1/p, where p and q are " +
                "indeterminates or positive reals. " +
                "At p = 1/lam and q = lam its two maps are conjugate to the two maps of this " +
                "module by the Moebius map M(x) = (x + s) / (s x + 1) with s = (lam - 1) / lam, " +
                "for lam != 0 and lam != 1/2; at lam = 1/2, s = -1 and M is constant, equal to " +
                "-1 at every x != 1, so it is no conjugacy there. For the other constants M(1) = " +
                "1, but M sends their root lam to (lam^2 + lam - 1) / lam^2, which is 1 only for " +
                "lam = 1, so the vertex set here is the image of the orbit of a different seed " +
                "(exact symbolic computation, not compiled in this repository). " +
                "The (u, v) families with integer parameters have a parabolic first map and are " +
                "not Moebius-conjugate to this pair for lam != 1: the invariant tr^2 / det of " +
                "the left map is (lam + 1)^2 / lam, which equals 4 only for lam = 1 (exact " +
                "computation, not compiled in this repository).")),
            Describe.Lean(
                DescribeId.Create("edge-back"),
                DeclarationHandle.Create(Module + "edgeBack"),
                H("The backward step"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a constant lam and a slope t in a field F with a linear order, edgeBack " +
                    "lam t is t / (lam (1 - t)) when t < 1 and lam (t - 1) otherwise. " +
                    "The order only selects the branch; it need not be compatible with the field " +
                    "operations. For a positive constant in a linearly ordered field, on " +
                    "positive slopes the first branch inverts the left map and the second " +
                    "inverts the right map (compiled in this module as two private lemmas of the " +
                    "characterization). Division follows the field convention x / 0 = 0. " +
                    "In a linearly ordered field (the order compatible with the operations, so 0 " +
                    "< 1), after reaching 1 the reading continues 1 -> 0 -> 0, since edgeBack " +
                    "lam 1 = lam (1 - 1) = 0 and edgeBack lam 0 = 0 / lam = 0 (compiled in this " +
                    "module as a private lemma of the test at any step). " +
                    "So reaching 1 is a hitting condition on the orbit, not a statement about " +
                    "where it ends, and the reading passes through 1 at most once (hand " +
                    "derivation). " +
                    "Without compatibility the continuation can differ: on the rationals with " +
                    "the reversed order and lam = -1 the reading goes 1 -> 0 -> 1 (compiled in a " +
                    "draft outside this repository, not compiled in this repository)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("edge-back-hits-vertex"),
                DeclarationHandle.Create(Module + "edgeVertex_of_iterate_edgeBack"),
                H("Reading back to a vertex certifies a vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every constant lam, every slope t and every n: if the n-th iterate " +
                        "of edgeBack lam at t is a vertex, and either that iterate equals 1 or " +
                        "lam != 0, then t is a vertex. " +
                        "The first branch says that a slope whose backward reading reaches 1 is " +
                        "a vertex, for every lam; its vertex premise is then supplied by the " +
                        "root. The second branch says that for lam != 0 the vertices are closed " +
                        "under preimages of the backward step. " +
                        "The order need not be compatible with the field operations: the proof " +
                        "uses only that t < 1 implies t != 1, the case split lam = 0 or lam != " +
                        "0, and 0 != 1 in a field.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). One step: if lam != 0 and t < 1, then " +
                        "t is the image of s = t / (lam (1 - t)) under the left map, lam s / (1 " +
                        "+ lam s) = t; otherwise t is the image of lam (t - 1) under the right " +
                        "map, 1 + lam (t - 1) / lam = t; so if edgeBack lam t is a vertex, so is " +
                        "t (a private lemma). " +
                        "For lam != 0 induction on n with this step gives the claim. For lam = 0 " +
                        "the backward step is constantly 0, which is fixed, so for n >= 1 the " +
                        "iterate is 0 != 1 and the first branch fails, while for n = 0 the " +
                        "iterate is t itself.")),
                    Paragraph(Text(
                        "Necessity of the disjunction. It cannot be dropped: for lam = 0 the " +
                        "backward step sends every slope to 0, and 0 is a vertex (the left child " +
                        "0 * 1 / (1 + 0 * 1) of the root), while for lam = 0 the vertices are " +
                        "exactly 1 and 0, so t = 2 with n = 1 reads back to a vertex without " +
                        "being one. " +
                        "These facts are compiled in the registration of this theorem, over the " +
                        "rationals; the failure of the statement without the disjunction is " +
                        "drawn from them by hand.")),
                    Paragraph(Text(
                        "Registration. The registration reads the equation of the iterate with 1 " +
                        "in the disjunctive hypothesis. The rejected target 0 fails: for lam = " +
                        "0, t = 2 and n = 1 both premises hold, the iterate 0 being a vertex " +
                        "equal to 0, while 2 is not a vertex (compiled in the registration of " +
                        "this theorem)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-back-characterization"),
                DeclarationHandle.Create(Module + "edgeVertex_iff_exists_iterate"),
                H("For a positive constant the backward reading characterizes the vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0 < lam. For every slope t, t is a vertex if and only if some " +
                        "iterate of edgeBack lam at t equals 1. " +
                        "The statement holds for every t, not only positive ones: for t <= 0 " +
                        "both sides are false, since vertices of a positive constant are " +
                        "positive and for t <= 0 the backward step t / (lam (1 - t)) is again at " +
                        "most 0, so 1 is never reached (hand derivation; the theorem covers this " +
                        "case).")),
                    Paragraph(Text(
                        "Proof (compiled in this module). The reverse half is the first branch " +
                        "of the hitting criterion. For the forward half, induction on the " +
                        "vertex: on positive slopes the backward step inverts both maps, " +
                        "edgeBack lam (lam t / (1 + lam t)) = t and edgeBack lam (1 + t / lam) = " +
                        "t, " +
                        "because a left child of a positive slope lies below 1 and a right child " +
                        "does not. Positivity of the vertices is the frozen lemma " +
                        "pos_of_edgeVertex of EdgeSubdivision.")),
                    Paragraph(Text(
                        "Necessity of 0 < lam. The forward half uses the compatibility of the " +
                        "order with the field operations through the positivity of the vertices " +
                        "(pos_of_edgeVertex), and so do the invariant-set and cycle exclusions. " +
                        "The forward half fails without 0 < lam. " +
                        "For lam = 0 the slope 0 is a vertex, the left child 0 * 1 / (1 + 0 * 1) " +
                        "of the root, while the backward reading stays at 0 (compiled in the " +
                        "registration of this theorem). " +
                        "For lam = -1 the slope 0 is a vertex, the left child -1 / 0 = 0 of the " +
                        "root under the field convention, and the backward reading stays at 0 " +
                        "(compiled in a draft outside this repository, not compiled in this " +
                        "repository). " +
                        "For every lam < -1 the vertex 1 + 1 / lam lies in (0, 1); the backward " +
                        "step sends (0, 1) into the negative slopes and the negative slopes into " +
                        "(0, 1 / |lam|), a subset of (0, 1), so the reading never reaches 1 " +
                        "(compiled in a draft outside this repository, not compiled in this " +
                        "repository). " +
                        "For -1 < lam < 0 it is not determined whether the forward half holds " +
                        "for any constant. Individual vertices do read back: for lam = -1/2 the " +
                        "vertex 1 + 1 / lam = -1 goes to -1 / ((-1/2) * 2) = 1 in one step " +
                        "(compiled in a draft outside this repository, not compiled in this " +
                        "repository)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-back-invariant-set"),
                DeclarationHandle.Create(Module + "not_edgeVertex_of_invariant"),
                H("A set closed under the backward step that misses 1 contains no vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0 < lam and let S be a set of slopes with edgeBack lam t in S for " +
                        "every t in S, and 1 not in S. Then no element of S is a vertex. " +
                        "This is a helper: its proof binds the characterization to " +
                        "Set.MapsTo.iterate of Mathlib, and its consumer is the private core " +
                        "lemma of the cycle exclusion, which applies it to the set 2, lam, u_0, " +
                        "..., u_(m+1).")),
                    Paragraph(Text(
                        "Proof (compiled in this module). By the characterization a vertex t has " +
                        "an iterate equal to 1; the set S is closed under every iterate of the " +
                        "backward step (Set.MapsTo.iterate), so that iterate lies in S, " +
                        "contradicting 1 not in S.")),
                    Paragraph(Text(
                        "Necessity of 0 < lam, by the same three examples: for lam = 0 the set " +
                        "{0} (compiled in the registration of this theorem); for lam = -1 the " +
                        "set {0} (compiled in a draft outside this repository, not compiled in " +
                        "this repository); " +
                        "for lam < -1 the set of negative slopes together with (0, 1), which " +
                        "contains the vertex 1 + 1 / lam (compiled in a draft outside this " +
                        "repository, not compiled in this repository).")),
                    Paragraph(Text(
                        "Strength of the hypothesis (hand derivation). Since edgeBack lam 1 = 0, " +
                        "a set closed under the backward step that misses 0 also misses 1. " +
                        "So the variant with the hypothesis 0 not in S is the weaker theorem, " +
                        "and 1 not in S is the weaker hypothesis of the two."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-back-any-step"),
                DeclarationHandle.Create(Module + "edgeVertex_iff_iterate_edgeBack"),
                H("Testing a slope at any step of the backward reading"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0 < lam. For every slope t and every n, t is a vertex if and only " +
                        "if the n-th iterate of edgeBack lam at t is a vertex, or that iterate " +
                        "equals 0 and the j-th iterate equals 1 for some j < n. " +
                        "So vertexhood can be tested at any step of the backward reading: the " +
                        "readings of a vertex are vertices up to the step that reads 1, and 0 " +
                        "afterwards.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Forward: let t be a vertex; by the " +
                        "characterization its reading equals 1 at some step N. If n <= N, the " +
                        "n-th reading reads back to 1 in N - n more steps, so it is a vertex by " +
                        "the hitting criterion. If N < n, the n-th reading is 1 read n - N >= 1 " +
                        "more steps, which is 0 since edgeBack lam 1 = 0 and edgeBack lam 0 = 0 " +
                        "(a private lemma), and j = N is the earlier step. " +
                        "Reverse: the first disjunct is the branch lam != 0 of the hitting " +
                        "criterion, the second its branch that reads 1, at step j.")),
                    Paragraph(Text(
                        "Consequence. For a positive constant, a slope whose reading is negative " +
                        "at some step is not a vertex: a negative value is neither a vertex, by " +
                        "the frozen lemma pos_of_edgeVertex, nor 0 (compiled in a draft outside " +
                        "this repository; not a declaration of this module). " +
                        "The values u_k with k >= m + 2 of the cycle exclusion are negative, and " +
                        "that branch of its proof is this consequence.")),
                    Paragraph(Text(
                        "Necessity of 0 < lam, in each direction. " +
                        "The reverse direction fails for lam = 0, t = 2 and n = 1: the first " +
                        "reading of 2 is 0, which is a vertex for the constant 0, while for the " +
                        "constant 0 the vertices are 1 and 0, so 2 is not one (compiled in the " +
                        "registration of this theorem). " +
                        "The forward direction fails for lam = -1/3, t = -2 and n = 1: -2 = 1 + " +
                        "1 / lam is a vertex, its first reading is -2 / ((-1/3) 3) = 2, and 2 " +
                        "is not a vertex of -1/3 by the frozen theorem edgeVertex_num_den, since " +
                        "3 does not divide 2 - 1, nor is it 0 (compiled in a draft outside this " +
                        "repository, not compiled in this repository). " +
                        "The forward direction also holds for lam = 0: there the vertices are 1 " +
                        "and 0 and every reading after the start is 0, a vertex (hand " +
                        "derivation, not compiled in this repository). " +
                        "The hypothesis is not the exact domain: for lam = -1 the vertices are 1 " +
                        "and 0, the reading goes 1 -> 0 -> 0, and the equivalence holds for " +
                        "every slope and every step (compiled over the rationals in a draft " +
                        "outside this repository, not compiled in this repository). " +
                        "For the other negative constants it is not determined. " +
                        "The reverse direction under its own weaker hypotheses, lam != 0 or a " +
                        "reading equal to 1, is the hitting criterion.")),
                    Paragraph(Text(
                        "Form. The trajectory form, that there is N such that the readings up " +
                        "to step N are vertices, the N-th equals 1 and the later ones are 0, is " +
                        "equivalent to this theorem together with the characterization, up to " +
                        "the computations edgeBack lam 1 = 0 and edgeBack lam 0 = 0. That the " +
                        "trajectory form characterizes the vertices follows from this theorem, " +
                        "the characterization and those computations (compiled in a draft " +
                        "outside this repository, not compiled in this repository); that the " +
                        "trajectory form with the characterization gives this theorem back is a " +
                        "hand derivation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-back-cycle"),
                DeclarationHandle.Create(Module + "not_edgeVertex_of_cycle"),
                H("Slopes reading back into the orbit of 2 when lam^m (1 + lam^2) = 1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0 < lam and m a natural number with lam^m (1 + lam^2) = 1, and for " +
                        "every natural number k write u_k for the slope with u_k (1 - lam) = " +
                        "lam^k (1 + lam) - lam. Then no slope t is a vertex if, for some n, the " +
                        "n-th iterate of edgeBack lam at t is 2, lam, or u_k for some k. " +
                        "For k <= m + 1 the values u_0, ..., u_(m+1) are, together with 2 and " +
                        "lam, the points of a set that the backward step maps into itself " +
                        "(compiled in this module); for k >= m + 2 they are negative (compiled " +
                        "in this module), for example u_(m+2) = -lam^(m+1) (hand derivation). " +
                        "Taking n = 0 gives the listed values themselves, and t = 2 the source " +
                        "form. " +
                        "For m = 0 the relation forces lam = 0, so the statement is vacuous " +
                        "there; no hypothesis 1 <= m is added.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). The relation gives lam < 1, lam^k (1 + " +
                        "lam) > 1 for k <= m, since lam^m (1 + lam) > lam^m (1 + lam^2) = 1, and " +
                        "lam^k (1 + lam) < 1 for m + 1 <= k, since lam^(m+1) (1 + lam) = lam^m " +
                        "(lam + lam^2) < lam^m (1 + lam^2) = 1. " +
                        "Core lemma (private): no point of S = {2, lam, u_0, ..., u_(m+1)} is a " +
                        "vertex. It applies the invariant-set exclusion once S is closed under " +
                        "the backward step and misses 1. Closure, point by point: 2 -> lam; lam " +
                        "-> lam / (lam (1 - lam)) = u_0; " +
                        "for k <= m, u_k > 1, which is equivalent to lam^k (1 + lam) > 1, and " +
                        "then u_k -> lam (u_k - 1) = u_(k+1); " +
                        "finally u_(m+1) (1 + lam^2) = lam^2, so u_(m+1) < 1 and u_(m+1) -> lam. " +
                        "The same inequalities show that 1 is not in S. " +
                        "Public statement: if t were a vertex, by the test at any step its n-th " +
                        "reading is a vertex or equals 0. " +
                        "If it is a vertex, it is positive (the frozen lemma " +
                        "pos_of_edgeVertex); the values 2, lam and u_k for k <= m + 1 contradict " +
                        "the core lemma, and for k >= m + 2 the value u_k (1 - lam) = lam " +
                        "(lam^(k-1) (1 + lam) - 1) is negative, so u_k is negative, against " +
                        "positivity; this branch is the consequence of the test at any step " +
                        "stated there. " +
                        "If it equals 0, it is none of the listed values: 2 " +
                        "!= 0, lam > 0, u_0 (1 - lam) = 1, and for k >= 1, u_k = 0 would require " +
                        "lam^(k-1) (1 + lam) = 1, which fails both for k - 1 <= m and for k - 1 " +
                        ">= m + 1. " +
                        "That the readings of a vertex are vertices, hence positive, until the " +
                        "reading reaches 1, and 0 afterwards, is the test at any step.")),
                    Paragraph(Text(
                        "Strength. The index k carries no bound. Slopes with a negative reading " +
                        "are covered by the test at any step and need no relation, so they are " +
                        "not part of the hypothesis of this theorem; the values u_k with k >= m " +
                        "+ 2 are negative, and that branch of the proof is the consequence of " +
                        "the test at any step.")),
                    Paragraph(Text(
                        "Necessity of 0 < lam. It cannot be dropped altogether: lam = 0 and m = " +
                        "0 satisfy the relation 0^0 (1 + 0^2) = 1, and t = lam = 0 is a vertex " +
                        "that is itself in the set (n = 0; compiled in the registration of this " +
                        "theorem). " +
                        "For odd m the relation itself forces 0 < lam, since lam^m (1 + lam^2) = " +
                        "1 gives lam^m > 0; so the hypothesis matters only at m = 0 and for even " +
                        "m (hand derivation; compiled in a draft outside this repository, not " +
                        "compiled in this repository). " +
                        "For negative roots of the relation (for even m, -lam is a root together " +
                        "with lam) the backward reading follows the other branch, and for a " +
                        "general slope whether the conclusion holds is not determined. " +
                        "For the slope 2 there is a partial result by hand, not compiled in this " +
                        "repository and not stated in this delivery: EdgeVertex is defined by " +
                        "field operations only, so when the minimal polynomial of lam over the " +
                        "rationals is an even polynomial, the field automorphism of Q(lam) " +
                        "sending lam to -lam fixes 2 and carries the fact that 2 is not a vertex " +
                        "from the positive root to the negative root; " +
                        "x^m (1 + x^2) - 1 is irreducible over the rationals and even for m = 2, " +
                        "4, 6, 8, 10, 12 (exact factorisation by computer algebra, not compiled " +
                        "in this repository).")),
                    Paragraph(Text(
                        "Members of the family, for example (hand derivation). For m = 1 the " +
                        "constant is the real root of x^3 + x - 1, an algebraic integer in (0, " +
                        "1); for m = 4 it is the positive root of x^6 + x^4 - 1; " +
                        "for m = 5 it is the positive root of x^5 + x^4 + x^3 - x - 1, a factor " +
                        "of x^7 + x^5 - 1 = (x^2 - x + 1)(x^5 + x^4 + x^3 - x - 1). " +
                        "The relation has no positive rational solution: for lam = a / b in " +
                        "lowest terms with b > 0 it reads a^m (a^2 + b^2) = b^(m + 2). For m = 0 " +
                        "this gives a^2 = 0, so lam = 0 directly, which is not positive. For m " +
                        ">= 1, a divides the left side, hence b^(m + 2), so a = 1 since a is " +
                        "coprime to b and positive, and then b^2 (b^m - 1) = 1, which has no " +
                        "solution. " +
                        "So the theorem has no instance over the rationals."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the hitting criterion, the characterization " +
                "and the cycle exclusion carry new content. " +
                "The invariant-set exclusion adds no content of its own: it is the forward half " +
                "of the characterization combined with Set.MapsTo.iterate of Mathlib; its " +
                "consumer is the private core lemma of the cycle exclusion. " +
                "The test at any step adds no content beyond the hitting criterion and the " +
                "characterization: it combines them with the computation that the reading after " +
                "1 stays at 0 and a comparison of two step counts; its consumer is the cycle " +
                "exclusion. " +
                "Private lemmas and their consumers: the one-step preimage lemma is consumed by " +
                "the hitting criterion; the two inversion lemmas for the left and right maps by " +
                "the characterization; " +
                "the bounds lam < 1, lam^k (1 + lam) > 1 for k <= m and lam^k (1 + lam) < 1 for " +
                "m + 1 <= k by the core lemma and by the cycle exclusion; the core lemma by the " +
                "cycle exclusion; the lemma that the reading after 1 stays at 0 by the test at " +
                "any step.")))));
}
