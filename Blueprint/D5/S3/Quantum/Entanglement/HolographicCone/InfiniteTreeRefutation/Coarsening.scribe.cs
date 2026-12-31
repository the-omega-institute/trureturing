using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class CoarseningDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Surjective boundary recoloring preserves finite tree models.",
        H("Coarsening"),
        Blocks(Paragraph(Text("Recoloring a graph through a surjection changes its partial boundary labels. A coarse coalition has precisely the cuts feasible for its full inverse image. The weights and cut costs agree, so their minimum entropies agree. The same underlying tree certifies tree topology. Consequently every tree realization of a fine vector induces a tree realization of its coarse vector.")))));
}
