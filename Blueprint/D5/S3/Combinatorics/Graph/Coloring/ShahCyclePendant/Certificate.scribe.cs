using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class CertificateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Refuted formulas give the finite forcing obligations when their clauses have the prescribed witnesses.",
        H("Clause interpretations for the octagon"),
        Blocks(
            Entry("shah-bipartite-refutation", "bipartiteAlternative_of_refutation", "The bipartite alternative",
                "A falsified negative path clause gives the red path. A falsified positive cycle clause gives the " +
                "blue cycle. Thus a crossing with neither witness satisfies any formula made of these clauses."),
            Entry("shah-ordered-bipartite-refutation", "bipartiteAlternative_of_ordered_refutation",
                "The bipartite alternative with order clauses",
                "Order the rows and columns by simultaneously relabeling the crossing. A refutation of the path, " +
                "cycle, and order clauses forces a path or cycle in the ordered crossing. The permutations carry " +
                "its injective witness back to the original coloring."),
            Entry("shah-matrix-refutation", "not_avoidingMatrix_of_refutation", "Exclusion of a marked matrix",
                "The positive clauses encode candidate sets of leaves in a row. The negative clauses " +
                "encode seven-vertex paths with marked endpoints and five unused marks. A falsified order " +
                "clause forces equality of the earlier entries and a first inversion within a block. " +
                "An avoiding matrix satisfies every clause, so an LRAT refutation excludes the matrix."))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
