using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement;

internal sealed class Q9CoherentExteriorFragmentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed face swaps transport two-term cancellation into agreement at the hub. Each coherent term requires a compensating term, and at equality every compensator has the opposite sign.",
        H("Coherent exterior fragments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("twice-card-le-directions-of-coherent-exterior-fragment"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9CoherentExteriorFragment.twice_card_le_directions_of_coherent_exterior_fragment"),
                H("Coherent exterior fragments"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Signed face swaps transport two-term cancellation into agreement at the hub. Each coherent term requires a compensating term, and at equality every compensator has the opposite sign."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("twice-card-le-directions-of-connected-exterior-fragment"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9CoherentExteriorFragment.twice_card_le_directions_of_connected_exterior_fragment"),
                H("Connected exterior fragments"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cancellation at the opposite corner of a face equates the signed contributions of its two directions at the hub. These equalities propagate along a connected family of faces. The exterior balance then requires at least as many compensating directions outside that family. In the nine-cube this excludes five occupied directions linked by a chain of such faces."))),
                DescribeRole.Theorem)),
        []));
}
