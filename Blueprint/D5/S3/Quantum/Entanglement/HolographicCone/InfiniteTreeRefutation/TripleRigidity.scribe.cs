using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class TripleRigidityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rigidity of split coordinates",
        H("Rigidity of split coordinates"),
        Blocks(Paragraph(Text("Tight subadditivity constraints pass separately to both summands. Complementation relates the two-leaf and one-leaf coordinates, allowing their values to be recovered from the coarse profile.")))));
}
