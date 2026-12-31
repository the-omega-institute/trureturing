using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class ColorProfilesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pure subadditivity profiles",
        H("Pure subadditivity profiles"),
        Blocks(Paragraph(Text("Separate the last color from a coalition and record its presence by a Boolean. For three new colors the profile instead records a subset of three labels. Complementation and disjoint union then express purity and subadditivity without a choice of vertex indexing.")))));
}
