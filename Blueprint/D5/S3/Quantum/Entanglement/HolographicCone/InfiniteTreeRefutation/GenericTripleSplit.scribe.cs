using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class GenericTripleSplitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Splitting an arbitrary boundary color",
        H("Splitting an arbitrary boundary color"),
        Blocks(Paragraph(Text("Move the chosen color to the last position by an equivalence. Turn its unique vertex into a bulk vertex and attach three leaves. The two possible sides of the old vertex give the exact minimum cut formula. Identifying the leaves recovers the original vector, so a tree or forest upstairs would realize it downstairs.")))));
}
