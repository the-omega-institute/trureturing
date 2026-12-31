using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class FiniteScopeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two fixed party counts",
        H("Two fixed party counts"),
        Blocks(Paragraph(Text("The tree assertion quantifies over all nowhere-zero extreme rays at a given party count. The second published ray contradicts it at six parties, and separating the two vertices of color E contradicts it at seven.")))));
}
