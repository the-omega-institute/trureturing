using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation;

internal sealed class GraphModelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted graph models and entropy",
        H("Weighted graph models and entropy"),
        Blocks(
            Paragraph(Text(
                "A finite graph has symmetric nonnegative edge capacities and a surjective partial boundary labeling."
                + " Each coalition has entropy equal to the minimum capacity of a cut respecting every label."
                + " A tree topology spans the full vertex set and contains every positive-capacity edge."
                + " Its other edges have zero capacity.")))));
}
