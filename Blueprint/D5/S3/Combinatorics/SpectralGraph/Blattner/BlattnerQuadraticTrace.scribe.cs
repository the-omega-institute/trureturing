using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerQuadraticTraceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic Trace for dyadic signed-path continuants.",
        H("Quadratic Trace"),
        Blocks(
            Paragraph(Text("Quadratic mirror coordinates give an exact trace-square identity in terms of nonzero diagonal defects and the central edge product."))),
        []));
}
