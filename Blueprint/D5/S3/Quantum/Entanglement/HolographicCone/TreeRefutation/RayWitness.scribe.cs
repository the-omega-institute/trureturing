using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation;

internal sealed class RayWitnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Graph realization and extremality of ray #111",
        H("Graph realization and extremality of ray #111"),
        Blocks(
            Paragraph(Text(
                "The published four-cycle with its boundary edges realizes the six-party ray and the purifier."
                + " The ray is positive on every nonempty proper coalition."
                + " Its tight subadditivity equations and complement equalities force each summand to be a scalar multiple of the ray.")))));
}
