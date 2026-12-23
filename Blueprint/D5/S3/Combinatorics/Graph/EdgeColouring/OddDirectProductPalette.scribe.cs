using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring;

internal sealed class OddDirectProductPaletteDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductPalette.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Assemble a total coloring from the base factor, the shared matching and the uncut residual factors.",
        H("An adjacent-distinguishing palette for odd products"),
        Blocks(
            Describe.Lean(DescribeId.Create("avd-odd-product-large"),
                DeclarationHandle.Create(Owner + "avd_odd_product_large"),
                H("Palette for odd column order at least five"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 2r+1 rows and odd column order n at least five, the base uses one " +
                    "color per row, the combined cut matching uses one shared color, and each residual factor " +
                    "uses two private colors. The total palette has 2r(n−1)+2 colors. At a vertex on the " +
                    "unmatched row the shared color is absent. Every other vertex is an endpoint of a cut " +
                    "and misses a private color of its factor. Each such omission confines the vertex to " +
                    "one endpoint row, so adjacent vertices have different local color sets."))),
                DescribeRole.Theorem))));
}
