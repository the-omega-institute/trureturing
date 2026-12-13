using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCubicGeometricRowsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic Geometric Rows for dyadic signed-path continuants.",
        H("Cubic Geometric Rows"),
        Blocks(
            Paragraph(Text("Deleting vertices and expanding the resulting intervals yields the coefficients of the cubic obstruction."))),
        []));
}
