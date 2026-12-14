using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class FiveLeafNormalizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normal form for avoiding colorings of the complete graph on twelve vertices.",
        H("The ten degree partitions"),
        Blocks(
            Paragraph(Text("Every color has positive degree at every vertex in an avoiding coloring. Choose the minimum incident color degree r, then the minimum degree s of a different color at a vertex realizing r. The chosen vertex can be moved to vertex zero and its colors permuted into degree order.")),
            Paragraph(Text("The three root degrees are positive, ordered, and sum to eleven. Minimize the edge string with these root degrees and the global lower-degree conditions fixed. Swapping nonroot vertices orders the root-row colors. For vertices with the same root color the same comparison orders the remaining rows at the first place they differ."))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/BalancedDoubleStars/ColoringCertificates")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/BalancedDoubleStars/SmallLeafCases"))
        ]));
}
