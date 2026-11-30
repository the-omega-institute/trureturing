using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Reliability;

internal sealed class HilbertDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Reliability/Hilbert.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/wuliluolai2026reliability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Triangular polynomial restriction yields independent classes in the quotient by the cut and cycle relations.",
        H("Cographic Hilbert function"),
        Blocks(
            Node("reliabilityH_coeff_le_finrank", "From graph reliability to graded dimension",
                "For a connected finite multigraph and a binary basis of simple cycles, the coefficient of every degree of the normalized reliability polynomial is at most the dimension of that degree of the cographic algebra over the field with two elements. The restriction-face monomials give independent classes by taking the constant coefficients in the ordered facet expansions.")),
        []));

    private static DocumentBlock Node(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
