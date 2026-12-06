using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary;

internal sealed class Q9HalfComponentExtractionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9HalfComponentExtraction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Orthogonal extraction of a Huang half component",
        H("Orthogonal extraction of a Huang half component"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("second-half-agrees-on-piece"),
                DeclarationHandle.Create(Module + ".second_half_agrees_on_piece"),
                H("The eigenword agrees with the independent lift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write T for the Huang operator on the eight retained " +
                        "coordinates. The first coordinate splits an eigenvalue-three word into " +
                        "a first half a and an opposite half (3I − T)a. Symmetry and T² = 8I give " +
                        "the lift pairing 18⟨a,b⟩ − 6⟨a,Tb⟩.")),
                    Paragraph(Text("If a and b have disjoint supports with no edge between " +
                        "them, the pairing is zero. When the lift of a is ternary and the " +
                        "opposite half of the whole word has magnitude at most one, the " +
                        "pointwise deficits in the pairing are nonnegative. Their sum is zero, " +
                        "so the two words agree wherever the opposite half of the lift is nonzero.")),
                    Paragraph(Text("For Hong–Wu–Xia Problem 2, the six-leaf K3,3 half " +
                        "configuration motivates the extraction. Its independent lift has 54 " +
                        "vertices. Extracting it rules out the disconnected compression of a " +
                        "connected order-126 balanced cubic component."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Graph/HypercubeCritical/BalancedCriticalSpectrum"))
        ]));
}
