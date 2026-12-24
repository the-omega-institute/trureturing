using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures.AdjointCantorvalDistance;

internal sealed class EndpointsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/AdjointCantorvalDistance/Endpoints.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Continuity at the low-ratio endpoints in Problem 10.4.",
        H("Continuity at one quarter and at the lower join"),
        Blocks(
            Describe.Lean(DescribeId.Create("continuous-at-quarter"),
                DeclarationHandle.Create(Owner + "continuousAt_quarter"),
                H("Continuity at one quarter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("At q=1/4, the normalized and literal centers are continuous in the Hausdorff metric. The intersection formula sends every nearby fundamental-band point into one of the quarter-range pieces. In the other direction, every fixed discrete distance persists because its coordinate is strictly negative. The upper slice has cutoff zero, with positive missing sums accumulating there via the first affine branch. Strictly surviving upper points, the recovered cutoff, and their scaled copies give local approximations to every point. Compactness upgrades these pointwise approximations to an estimate for the whole center."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("continuous-at-lower-join"),
                DeclarationHandle.Create(Owner + "continuousAt_lower_join"),
                H("Continuity at the lower join q=69/250"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Both center maps are Hausdorff continuous at q=69/250. The compact recursion bounds K(p) above by p/(1+p). At the join, the second-power candidate has strictly negative coordinate and the third-power coordinate lies strictly above that bound. The latter inequality also excludes all higher indices and the upper slice. The strict inequalities persist on an open interval about the join, where the exact center is zero together with the scales of p−p². These scales admit a uniform Lipschitz bound.")),
                    Paragraph(Text("The paper gives the middle-range center formula in Theorem 6.2, records its low-ratio overlap in Remark 6.3, and classifies continuity on the open middle interval in Theorem 8.12. The local argument treats both sides of the endpoint in Problem 10.4."
                        + " https://arxiv.org/html/2612.09143v1#S6.Thmtheorem2"
                        + " https://arxiv.org/html/2612.09143v1#S6.Thmtheorem3"
                        + " https://arxiv.org/html/2612.09143v1#S8.Thmtheorem12"))),
                DescribeRole.Theorem))));
}
