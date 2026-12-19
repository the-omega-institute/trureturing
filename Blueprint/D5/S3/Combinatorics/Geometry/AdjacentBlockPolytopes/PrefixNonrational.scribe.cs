using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class PrefixNonrationalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PrefixNonrational.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An infinite binary capacity word can have a nonrational path-prefix lattice series.",
        H("Infinite path prefixes over two capacities"),
        Blocks(
            Node("injective", "Prefixes distinguish capacity words", "binaryPrefixSeries_injective",
                "At block size one and dilation one, a first differing terminal capacity gives different counts. The larger capacity allows the assignment with terminal height two and all earlier heights zero, in addition to every assignment for the smaller capacity."),
            Node("nonrational", "Existence of a nonrational prefix series", "exists_nonrational_binaryPrefix",
                "Binary words are uncountable by diagonalization. Rational series over the rationals are determined by pairs of rational polynomials with a nonzero denominator, so they cannot contain every series in this injective family.")),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer"))]));

    private static DocumentBlock Node(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-prefixnonrational-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
