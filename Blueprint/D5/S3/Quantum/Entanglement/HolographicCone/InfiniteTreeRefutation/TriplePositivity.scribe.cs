using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class TriplePositivityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positivity after splitting",
        H("Positivity after splitting"),
        Blocks(Paragraph(Text("Coalitions containing one or two leaves pay a positive singleton cost. With no leaves or all three, positivity follows from the corresponding proper nonempty old coalition.")))));
}
