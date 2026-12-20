using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCubicCoordinateRowsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic Coordinate Rows for dyadic signed-path continuants.",
        H("Cubic Coordinate Rows"),
        Blocks(
            Paragraph(Text("The cubic residue classes supply explicit coefficient rows indexed by the mirrored sign coordinates."))),
        []));
}
