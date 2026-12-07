using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9ThreeMixedSplitParityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThreeMixedSplitParity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The parity pairing excludes a split into two and one on a covering three-bank overlap.",
        H("Three covering mixed banks have a common transverse parity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-three-mixed-split-parity"),
                DeclarationHandle.Create(Module + ".no_three_mixed_split"),
                H("A covering three-bank overlap cannot split its transverse parity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Shortening the self-dual transverse code to the two colour supports gives orthogonal complements on their three common banks. One restriction is a line. Since each common coordinate is occupied, its generator has three nonzero entries. Thus the line colour has one repeated raw support on the repeated parity, and its third bank is obtained by the signed free involution.")),
                    Paragraph(Text("The other colour's plane equation expresses the twist of its third field as a linear combination of the first two. If the line colour had at least two sites in both of its raw supports, the common distance-four shells would bound the third field and the union of the first two supports by two sites each. The twist sends one site to five and two sites to at least six, because two distinct one-flip neighbourhoods share at most two sites.")),
                    Paragraph(Text("The line colour consequently has a singleton. The other parity carries its coherent five-leaf image, which cannot satisfy real exterior cancellation. This excludes split parity in the three-mixed, no-empty branch of Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
                DescribeRole.Theorem)),
        []));
}
