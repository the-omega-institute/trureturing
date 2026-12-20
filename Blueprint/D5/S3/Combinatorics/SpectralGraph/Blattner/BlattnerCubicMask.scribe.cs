using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCubicMaskDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic Mask for dyadic signed-path continuants.",
        H("Cubic Mask"),
        Blocks(
            Paragraph(Text("Masks record the support of affine coefficient rows for the four cubic residue labels."))),
        []));
}
