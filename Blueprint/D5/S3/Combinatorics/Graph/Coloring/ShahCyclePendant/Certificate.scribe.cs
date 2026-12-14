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
            Entry("shah-matrix-refutation", "not_avoidingMatrix_of_refutation", "Exclusion of a marked matrix",
                "Under avoidance, every row and path clause holds. A falsified mixed clause forces equality " +
                "of the earlier entries and a first inversion, contradicting the row or column order. " +
                "A refutation of such a formula therefore excludes the avoiding matrix."))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
