using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCubicReadoutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic Readout for dyadic signed-path continuants.",
        H("Cubic Readout"),
        Blocks(
            Paragraph(Text("Weighted row combinations give the affine coefficient conditions used to discard cubic residue labels."))),
        []));
}
