using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class ColorProfileTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "From profiles to entropy vectors",
        H("From profiles to entropy vectors"),
        Blocks(Paragraph(Text("Partition each coalition into its old and new colors. Reconstructing the coalition from the two parts transfers strict positivity and rigidity of decompositions to all coordinates, including complements.")))));
}
