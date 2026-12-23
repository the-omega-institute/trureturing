using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring;

internal sealed class ResidualPrivateColorsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Alternating along the even paths of each cut residual factor gives two private colors.",
        H("Private colors on residual edges"),
        Blocks(
            Describe.Lean(DescribeId.Create("uncut-edges"), DeclarationHandle.Create(Owner + "uncutEdges"),
                H("Uncut factor edges"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The support is the native residual factor edge set with its selected matching removed."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("private-omitted"), DeclarationHandle.Create(Owner + "privateOmitted"),
                H("Endpoints missing a private color"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A cut of this factor omits true at its source and false at its target."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("residual-private-colors"), DeclarationHandle.Create(Owner + "residual_private_colors"),
                H("Exact private color support"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every vertex each private color occurs at most once. A color is absent exactly at the " +
                    "corresponding endpoint of a cut in this factor. The ordinary and half-offset cases both " +
                    "include the cyclic wrap."))),
                DescribeRole.Theorem))));
}
