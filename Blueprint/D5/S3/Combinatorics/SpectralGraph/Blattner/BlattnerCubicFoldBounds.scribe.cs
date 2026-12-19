using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCubicFoldBoundsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic Fold Bounds for dyadic signed-path continuants.",
        H("Cubic Fold Bounds"),
        Blocks(
            Paragraph(Text("Reflection gives a trace congruence and sharper bounds on real parts of roots when two defects remain."))),
        []));
}
