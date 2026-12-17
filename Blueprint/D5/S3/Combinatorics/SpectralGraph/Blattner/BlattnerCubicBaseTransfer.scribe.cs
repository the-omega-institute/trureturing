using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCubicBaseTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic Base Transfer for dyadic signed-path continuants.",
        H("Cubic Base Transfer"),
        Blocks(
            Paragraph(Text("Transfer recurrences give the initial and induced terms of the uniform cubic obstruction."))),
        []));
}
