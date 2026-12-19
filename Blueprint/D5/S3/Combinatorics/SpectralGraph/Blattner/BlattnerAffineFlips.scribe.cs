using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerAffineFlipsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mirror-pair flips act affinely on low-degree coefficient residues.",
        H("Affine Flips"),
        Blocks(
            Paragraph(Text("Modulo eight, flipping mirror pairs changes the relevant coefficient residues by affine functions of the flips."))),
        []));
}
