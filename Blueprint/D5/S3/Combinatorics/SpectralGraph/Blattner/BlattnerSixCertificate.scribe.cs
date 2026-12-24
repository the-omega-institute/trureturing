using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerSixCertificateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A modular checker tests the remaining residue class at dyadic level six.",
        H("Six Certificate"),
        Blocks(
            Paragraph(Text("The checker works on modular coefficients indexed by a recovered sign coordinate. Its soundness turns an accepted coordinate into a vanishing cubic coefficient."))),
        []));
}
