using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TernaryDoubleCover;

internal sealed class WhiteInequalityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TernaryDoubleCover/WhiteInequality.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/white2026doublecovers");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "White's aggregated rigidity inequality",
        H("White's aggregated rigidity inequality"),
        Blocks(
            Node("aggregated_rigidity", "White's inequality (3)",
                "For an exact indexed double cover in dimension six, the sum of (3k minus 12) times 2 to the power k is bounded above by twice the sum of (6 minus k) choose two times 2 to the power k, plus 2187. Line incidence and the planar crossing inequality bound the same pair-of-axes count.", DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/TernaryDoubleCover/BoxModel")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity"))]));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("white-inequality-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(prose))), role);
}
