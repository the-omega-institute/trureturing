using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.SevenParty;

internal sealed class RayWitnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The split E graph",
        H("The split E graph"),
        Blocks(Paragraph(Text("The two occurrences of E receive distinct labels. Direct minimum cut evaluations give positive coordinates on all nontrivial coalitions. Active subadditivity equalities force every summand to have the same coordinate ratios.")))));
}
