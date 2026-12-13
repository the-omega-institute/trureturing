using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerQuadraticCancellationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic Cancellation for dyadic signed-path continuants.",
        H("Quadratic Cancellation"),
        Blocks(
            Paragraph(Text("Trace and finite-prefix arguments reduce cancellation to vanishing of the required even-indexed diagonal weights."))),
        []));
}
