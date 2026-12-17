using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials.Mizukai;

internal sealed class OpenComparisonDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Polynomials/Mizukai/OpenComparison.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/mizukai2026negami");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two simple graphs have equal Negami polynomials and nonisomorphic rank/edge-bigraded "
        + "Negami algebras over every field.",
        H("Equal Negami polynomials and distinct bigraded algebras"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mizukai-comparison-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("The two graphs and their bigraded algebras"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "On vertices 0 through 6, write ij for the edge with endpoints i and j. "
                        + "The common edge set is 01, 02, 03, 04, 06, 12, 13, 15, 16, 23, 24, 45. "
                        + "G adds 46 and H adds 35. For every field K, the claim asserts equality of "
                        + "the polynomials over the integers and excludes every K-algebra equivalence "
                        + "that maps each rank/edge homogeneous piece onto its counterpart.")),
                    Paragraph(Text(
                        "Equation (1) sums over actual edge subsets. The three exponents count "
                        + "spanning components, selected edges and omitted edges. Isolated vertices "
                        + "are retained. The algebra in Definition 9.1 of arXiv v2 is the rank-associated graded "
                        + "of the polynomial quotient by the squares of the individual edge variables. "
                        + "Lemma 9.2 describes its subset basis. A product is the union basis vector "
                        + "when the subsets are disjoint and their ranks add, and zero otherwise."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mizukai-open-comparison"),
                DeclarationHandle.Create(Owner + "mizukai_open_comparison"),
                H("A counterexample over every field"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The polynomial proof matches subsets omitting the added edge by identity. "
                        + "For subsets containing that edge, it reindexes the common edges by a "
                        + "bijection matching the contracted endpoints. The matching preserves "
                        + "spanning component counts and both edge exponents.")),
                    Paragraph(Text(
                        "The endpoint labels biject to the actual graph edges. Reindexing each "
                        + "subset preserves its spanning subgraph, rank and cardinality. Squarefree "
                        + "monomials form a basis of the quotient by squares. In rank d, Lean takes "
                        + "the subspace spanned by monomials of rank at most d modulo the subspace "
                        + "of smaller ranks. The edge-count pieces are spanned by the classes of "
                        + "the prescribed size. Their readout into the basis algebra preserves "
                        + "the product induced by quotient multiplication. This gives the "
                        + "product from (1,1) and (2,3) into (3,4) used by the obstruction.")),
                    Paragraph(Text(
                        "In bidegree (1,1), take the span of the kernels of multiplication by all "
                        + "nonzero elements in bidegree (2,3). A bigraded isomorphism transports "
                        + "this span, allowing arbitrary changes of basis within each piece. "
                        + "The finite certificates identify the rank-two triples and distinguish "
                        + "the output coordinates of nonzero edge–triangle products. The span "
                        + "therefore counts the edges covered by triangles. Its dimensions are "
                        + "11 for G and 12 for H."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mizukai-2026-negami-open-comparison"),
                    ResolutionKind.Proved))), []));
}
