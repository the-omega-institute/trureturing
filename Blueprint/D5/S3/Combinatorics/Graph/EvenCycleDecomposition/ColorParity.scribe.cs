using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EvenCycleDecomposition;

internal sealed class ColorParityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/diko2026even");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cut parity forces distinct direct and attachment colors and gives a three-label rule at cubic vertices.",
        H("Cut parity and four-color labels"),
        Blocks(
            Theorem("degree-sum", "sum_degrees", "Degree sums and cuts",
                "For a finite loopless edge set, sum the degrees over a subset of vertices. An internal edge contributes twice and a crossing edge contributes once. Consequently a graph with even degrees has even cut size."),
            Theorem("attachment-color", "attachment_colors_eq", "A common color at a two-edge cut",
                "Under the color parity laws, every color meets the cut in an even number of edges. If the cut consists of two distinct attachments, the two attachments must have the same color."),
            Theorem("attachment-interior-parity", "even_internal_attachment_color", "Parity in the attachment color",
                "For a two-edge cut with a common attachment color, every other color has even internal edge count. An even total internal edge count therefore forces the attachment color to have even internal edge count as well."),
            Theorem("closure-parity", "closure_cut_and_internal", "Closing the attachment side",
                "Suppose an edge subset contains the two attachments and the direct edge between their outside endpoints. If both outside endpoints have degree at most two in that subset, adjoining the two endpoints closes the cut in the subset. The internal edge count increases by exactly three."),
            Theorem("direct-color", "direct_color_ne_attachment", "Distinct direct and attachment colors",
                "Assume the interior has even total edge count. If the direct edge had the common attachment color, the degree bounds in that color would close the expanded vertex set with exactly three additional internal edges. The color parity law requires an even count on this expanded closed set, a contradiction."),
            Theorem("cubic-xor", "cubic_xor", "Three nonzero labels at a cubic vertex",
                "Represent the four colors by two bits. Take three pairs, each with distinct colors, and assume each color occurs an even number of times among the six entries. The three pairwise bitwise sums are nonzero and sum to zero, so they are pairwise distinct."),
            Theorem("decomposition-parity", "coloringParity", "The edge coloring from a decomposition",
                "Give each graph edge the color of the unique cycle that contains it. The resulting color classes have even degrees and have even internal edge count on each set with no crossing edge of that color."),
            Theorem("decomposition-degree-bound", "degree_le_two", "Degree bound in each color",
                "The induced edge coloring of a colored even cycle decomposition has at most two edges of any one color incident with a vertex."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
