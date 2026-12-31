using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class ScalingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive scaling of graph entropies",
        H("Positive scaling of graph entropies"),
        Blocks(Paragraph(Text("Multiplying capacities by a positive scalar scales every cut minimum and preserves the support. Dividing both summands of a decomposition by that scalar transfers extremality back to the scaled vector.")))));
}
