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
                "For a finite loopless edge set, sum the degrees over a subset of vertices. An internal edge contributes twice and a crossing edge contributes once. If every vertex in the subset has even degree, the cut has even size."),
            Theorem("attachment-color", "attachment_colors_eq", "A common color at a two-edge cut",
                "In a loopless graph satisfying the color parity laws, each color meets the cut in an even number of edges. If the cut is exactly the set of the two attachments, they must have the same color."),
            Theorem("attachment-interior-parity", "even_internal_attachment_color", "Parity in the attachment color",
                "Assume the color parity laws and that the cut is exactly the set of the two attachments, which have the same color. Every other color has even internal edge count. An even total internal edge count therefore forces the attachment color to have even internal edge count as well."),
            Theorem("closure-parity", "closure_cut_and_internal", "Closing the attachment side",
                "Suppose the cut consists of two distinct attachments. An edge subset contains both attachments and the direct edge joining their outside endpoints. If both outside endpoints have degree at most two in that subset, adjoining them closes the cut in the subset and increases its internal edge count by exactly three."),
            Theorem("direct-color", "direct_color_ne_attachment", "Distinct direct and attachment colors",
                "Assume the graph is loopless, satisfies the color parity laws, and has a cut of two distinct attachments with even total internal edge count. Suppose the direct edge joins their outside endpoints in the graph and each endpoint has degree at most two in the common attachment color. If the direct edge had that color, adjoining both endpoints would close the cut in that color and add exactly three internal edges to its even count, contradicting the color parity law."),
            Theorem("cubic-xor", "cubic_xor", "Three nonzero labels at a cubic vertex",
                "Represent the four colors by two bits. Take three pairs, each with distinct colors, and assume each color occurs an even number of times among the six entries. The three pairwise bitwise sums are nonzero and sum to zero, so they are pairwise distinct."),
            Theorem("decomposition-parity", "coloringParity", "The edge coloring from a decomposition",
                "In a colored even cycle decomposition with palette Fin 4, give each graph edge the color of the unique cycle that contains it. The resulting color classes have even degrees and have even internal edge count on each set with no crossing edge of that color."),
            Theorem("decomposition-degree-bound", "degree_le_two", "Degree bound in each color",
                "The induced edge coloring of a colored even cycle decomposition with palette Fin 4 has at most two edges of any one color incident with a vertex."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
