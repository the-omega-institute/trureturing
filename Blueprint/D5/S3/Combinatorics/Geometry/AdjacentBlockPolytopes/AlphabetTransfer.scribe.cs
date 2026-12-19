using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class AlphabetTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sum of letter transfers enumerates all words of each length.",
        H("Finite-alphabet aggregate length series"),
        Blocks(
            Node("products", "Sum of ordered products", "sum_wordProduct",
                "Independent letter choices at every position expand the corresponding power of the sum of letter transfers."),
            Node("path", "Aggregate path coefficients", "coeff_alphabetPathSeries",
                "The coefficient sums the path observations of all words of that length. The common height bound and positive block size identify these observations with the path lattice counts."),
            Node("cycle", "Aggregate cycle coefficients", "coeff_alphabetCycleSeries",
                "The coefficient sums the traces of all ordered products at that length, starting at three edges for labeled cycles."),
            Node("rational", "Rationality of the finite-word sums", "alphabet_wordSeries_rational",
                "For a finite family of row-column observations, the finite transfer resolvent and ordered-word sum give a common visible determinant denominator det(I−yA), with constant term one. Taking the initial weight and all-ones observation for paths or matching coordinate observations for traces gives the corresponding aggregate rationality. Cancellation may occur. Distinct letters with the same threshold retain their multiplicities.")),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer"))]));

    private static DocumentBlock Node(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-alphabettransfer-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
