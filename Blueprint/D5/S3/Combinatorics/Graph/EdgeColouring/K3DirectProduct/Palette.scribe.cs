using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.K3DirectProduct;

internal sealed class K3DirectProductPaletteDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A six-color witness attains the adjacent-degree lower bound at order three.",
        H("The palette threshold in the three-by-three direct product"),
        Blocks(
            Paragraph(Text("Each vertex has degree four. The adjacent-degree obstruction " +
                "for equal-degree neighbors requires at least six colors.")),
            Describe.Lean(DescribeId.Create("three-total"), DeclarationHandle.Create(Owner + "threeTotal"),
                H("Six-color total coloring"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The vertex uses its row color. If the two coordinates of an edge advance in agreeing cyclic directions, the edge uses the third row's color. If the directions oppose, it uses the third column's color from the disjoint column palette."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("three-total-colors"), DeclarationHandle.Create(Owner + "threeTotal_colors"),
                H("Color set at each vertex"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The vertex color and incident edge colors together exhaust the palette except for the vertex's column color."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("avd-three"), DeclarationHandle.Create(Owner + "avd_three"),
                H("Adjacent distinction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Adjacent vertices differ in column, so their missing colors differ. This construction gives an adjacent-vertex-distinguishing total coloring of the three-by-three product with six colors."))),
                DescribeRole.Theorem))));
}
