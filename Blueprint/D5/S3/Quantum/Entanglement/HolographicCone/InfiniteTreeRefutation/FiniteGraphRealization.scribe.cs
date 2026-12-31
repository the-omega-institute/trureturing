using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class FiniteGraphRealizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tree topology and acyclic support",
        H("Tree topology and acyclic support"),
        Blocks(Paragraph(Text("A finite indexing transports symmetric capacities and boundary labels to the graph model. Extend any acyclic positive support inside the complete graph to a spanning tree. The extra edges have zero capacity and every cut keeps its cost.")))));
}
