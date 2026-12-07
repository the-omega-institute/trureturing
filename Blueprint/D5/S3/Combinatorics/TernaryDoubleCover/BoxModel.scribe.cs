using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TernaryDoubleCover;

internal sealed class BoxModelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/white2026doublecovers");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Proper boxes and exact double covers",
        H("Proper boxes and exact double covers"),
        Blocks(
            Node("Point", "Points",
                "A point in dimension d assigns one of three colors to each of the d coordinates.", DescribeRole.Definition),
            Node("Box", "Proper boxes",
                "A box consists of one nonempty proper subset of the three colors at each coordinate.", DescribeRole.Definition),
            Node("k", "Two-element sides",
                "The number k of a box counts its two-element sides.", DescribeRole.Definition),
            Node("pts", "Points of a box",
                "The points of a box are the product of its coordinate sides.", DescribeRole.Definition),
            Node("IsDoubleCover", "Exact double cover",
                "Each point is in the boxes at exactly two indices. Distinct indices may carry equal boxes.", DescribeRole.Definition),
            Node("side_card", "Side sizes",
                "Every side of a proper ternary box has cardinality one or two.", DescribeRole.Theorem),
            Node("mem_pts", "Point membership",
                "A point is in a box precisely when it belongs to every coordinate side.", DescribeRole.Theorem),
            Node("card_pts", "Product volume",
                "The box cardinality is the product of the side cardinalities.", DescribeRole.Theorem),
            Node("card_pts_eq", "Volume from side counts",
                "A box with k two-element sides has 2 to the power k points.", DescribeRole.Theorem),
            Node("volume", "Total incidence",
                "Summing box volumes over an exact double cover gives twice the cardinality of the ternary cube.", DescribeRole.Theorem),
            Node("k_le", "Side-count bound",
                "The number of two-element sides is at most the dimension.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("box-model-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(prose))), role);
}
