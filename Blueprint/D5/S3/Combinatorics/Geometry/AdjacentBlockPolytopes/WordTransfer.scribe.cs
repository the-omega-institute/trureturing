using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class WordTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordered product counts path dilates and its trace counts labeled cycle dilates.",
        H("Transfer counts for arbitrary capacity words"),
        Blocks(
            Node("transfer", "Capacity-indexed transfer", "heightTransfer", DescribeRole.Definition,
                "Index rows and columns by the common bounded heights. The entry at row r and column s is the stars-and-bars weight of height s when r+s is within the integer threshold, and zero otherwise. The initial vector is the multiplicity of the starting height."),
            Node("path", "Path lattice-point count", "card_path_dilate", DescribeRole.Theorem,
                "For a path with at least two blocks, multiply the initial row vector by the capacity matrices in edge order and sum the final row entries. A first-height weight and one destination-height weight per edge contribute exactly one weight per block."),
            Node("cycle", "Labeled cycle lattice-point count", "card_cycle_dilate", DescribeRole.Theorem,
                "For a cycle with at least three blocks, take the trace of the ordered product including the closing edge. The closing edge contributes the weight of the first block, so all block weights occur once.")),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Kozlov/TransferCount"))]));

    private static DocumentBlock Node(string id, string title, string name, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-wordtransfer-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
