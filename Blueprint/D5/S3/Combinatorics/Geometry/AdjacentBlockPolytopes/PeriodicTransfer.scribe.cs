using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class PeriodicTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "All path and labeled cycle residue series share a visible period determinant denominator.",
        H("Periodic residues by edge length"),
        Blocks(
            Node("rational", "Common determinant denominator", "periodic_residue_rational", DescribeRole.Theorem,
                "Fix the block size and the common height bound, and take a nonempty period of integer thresholds at a fixed dilation. If M is the product of the transfer matrices of one period of length p, a common visible denominator in the edge-length variable y is det(I−y^p M). Its constant term is one and cancellation may occur. Multiplying either residue series by this polynomial gives a polynomial numerator. The proof observes powers of M with the residue prefix product and uses the finite transfer resolvent."),
            Node("path", "Path residue coefficients", "coeff_pathResidue", DescribeRole.Theorem,
                "For residue r, the coefficient at length kp+r is the ordered path product for k full periods followed by the first r letters. The series has zero constant coefficient because a path starts with at least one edge."),
            Node("cycle", "Cycle residue coefficients", "coeff_cycleResidue", DescribeRole.Theorem,
                "For residue r, the coefficient at length kp+r is the trace obtained by closing the fixed-phase prefix of k full periods followed by the first r letters. Lengths below three are omitted. Residue zero closes whole periods. At nonzero residue the terminal prefix factor remains and the cyclic labeling need not be periodic under rotation by p."),
            Node("support", "Support of the residue series", "coeff_periodicResidue_other", DescribeRole.Theorem,
                "Both series have zero coefficient at every edge length outside the specified residue."),
            Node("word-series", "Rationality of the ordered word series", "periodic_wordSeries_rational", DescribeRole.Theorem,
                "The common determinant rationality applies directly to the series of ordered path observations and labeled cyclic traces, with coefficients zero off the specified residue and below the respective minimum lengths. Under the positive block size, positive active capacities and common height bound of WordTransfer, these are actual lattice counts at the fixed nonnegative integer dilation.")),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Recurrence/FiniteTransferSeries"))]));

    private static DocumentBlock Node(string id, string title, string name, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-periodictransfer-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
