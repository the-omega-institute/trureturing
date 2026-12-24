using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerSchurExpansionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Schur Expansion for dyadic signed-path continuants.",
        H("Schur Expansion"),
        Blocks(
            Paragraph(Text("The modulo-sixteen continuant expansion computes the correction terms needed when decimating the alternating sign pattern."))),
        []));
}
