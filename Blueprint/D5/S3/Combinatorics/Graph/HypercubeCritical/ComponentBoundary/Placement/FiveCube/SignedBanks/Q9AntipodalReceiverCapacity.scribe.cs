using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9AntipodalReceiverCapacityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed transport and receiver capacity in the five-free-axis branch of Q9.",
        H("Star supports and exterior receiver capacity"),
        Blocks(
            Paragraph(Text("The 258-vertex branch of Hong, Wu and Xia’s Problem 2 uses five free coordinates and four transverse coordinates. https://arxiv.org/html/2610.09483v1#Thmproblem2")),
            Describe.Lean(
                DescribeId.Create("q9-five-cube-signed-star-support-sizes"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FiveCubeStarSupport.signed_support_sizes"),
                H("Signed transport of a five-leaf star"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("After normalizing the star centre to the all-ones word, its signed Huang transform has one central row and ten double-flip rows. The central row is supported when the sum of the five leaf labels is nonzero in the field with three elements. The double-flip row for two axes is supported exactly when their labels differ. Thus the three multiplicities of the leaf labels determine the size of the transformed support.")),
                    Paragraph(Text("If both support sizes are at most five and the input is nonzero, the ordered sizes are (1, 5), (5, 1), (4, 5), or (5, 4)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-antipodal-receiver-capacity"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9AntipodalReceiverCapacity.exterior_bank_card_le_choose"),
                H("Antipodal receivers restrict the chosen bank"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In an exterior bank with three incoming directions, the common free words of the three chosen source banks are occupied opposite vertices. Suppose they include a centre and k distinct free words at distance four from it. A chosen free word must be at odd distance from the centre and avoid all free neighbours of these receivers.")),
                    Paragraph(Text("Translate the centre to zero. The surviving free words have weight three, and each misses two axes. Those two axes must avoid the k axes indexing the distance-four receivers. The chosen bank therefore has at most binomial(5 − k, 2) vertices. For k equal to one, two, three, or at least four, the respective bounds are six, three, one, and zero."))),
                DescribeRole.Theorem)),
        []));
}
