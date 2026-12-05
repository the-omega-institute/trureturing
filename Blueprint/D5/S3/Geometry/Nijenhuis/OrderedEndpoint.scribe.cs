using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Nijenhuis;

internal sealed class OrderedEndpointDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Nijenhuis/OrderedEndpoint";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite endpoints of ordered Hamiltonian trajectories.",
        H("Finite endpoints of ordered Hamiltonian trajectories"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("orderedendpoint-configurationfield"),
                DeclarationHandle.Create(Module + ".configurationField"),
                H("Projected velocity in companion coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the invertible chart the configuration part of the original Hamiltonian field is (πz, πw+wπz). The matrix potential depends only on the base point."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orderedendpoint-originalendpoint"),
                DeclarationHandle.Create(Module + ".originalEndpoint"),
                H("Every zero approach reaches a finite simple wall"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Consider a trajectory in the ordered real invertible chart at levels E and J on an open physical-time interval, allowing either time orientation. Suppose the lower root tends to zero at the right end, which may initially be unbounded. Assume c(0)>0, positive leading coefficient and degree greater than two. Writing Q(s)=Es−J−c(s)/s, the level equations and the pole force the lower root to approach from below. If both roots were negative, they would both approach zero with velocities of the same sign. Strict increase of Q just below zero forces the positive ordered gap to increase, which rules out convergence to the double-zero corner. The pole and polynomial growth bound the positive root away from zero and infinity. The lower-root speed bounds the remaining physical time, and the upper-root speed is bounded. The endpoint has upper root a>0, finite separated momentum p and companion limits (−a,0,−p). The limiting data satisfy p²/2+c(a)/a=aE−J."))),
                DescribeRole.Theorem))));
}
