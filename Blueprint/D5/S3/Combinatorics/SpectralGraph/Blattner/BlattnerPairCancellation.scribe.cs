using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerPairCancellationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pair Cancellation for dyadic signed-path continuants.",
        H("Pair Cancellation"),
        Blocks(
            Paragraph(Text("Pair cancellation reduces the degree-two criterion to a condition on the smaller sign word. Keeping the recovered signs gives a bijective reconstruction."))),
        []));
}
