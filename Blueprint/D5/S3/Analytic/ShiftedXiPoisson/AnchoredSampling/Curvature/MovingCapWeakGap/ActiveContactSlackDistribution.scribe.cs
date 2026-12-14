using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ActiveContactSlackDistributionDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Triangular slack distribution below the moving-cap contact curve",
        H("The active-side slack distribution"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-active-slack-distribution"),
                DeclarationHandle.Create(
                    Moving + "ActiveContactSlackDistribution.moving_cap_active_slack_distribution"),
                H("Triangular limit for the physical slack"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At a radial root ρ use cap ρ/(1−tW) and weights (1,0,t⁵). "
                        + "Write a=5AD/(5A+D) for the effective coefficient of the normal quadratic term. "
                        + "There is a contact curve W⋆ of class C² at zero with W⋆(0)=k.")),
                    Paragraph(Text(
                          "For every η>0, choose β>0 and a neighborhood of (0,k). At each (t,W) there "
                        + "with t>0 and d=W⋆(t)−W>0, choose one attaining minimizer of value Q. "
                        + "Let μ be the q partial derivative of the reduced profile at its minimizing "
                        + "depth pair. Its slack is zero, and μ≥ad.")),
                    Paragraph(Text(
                          "Use Lebesgue measure on the original ordered depths and full-circle arc length. "
                        + "Condition on the samples with H<Q+εt², where 0<ε<β. For sample "
                        + "upper depth u₂, observe z=μ(1−u₂)/(tε). Put λ=μ/√(aε). For λ≥1, "
                        + "the conditioning mass is finite and positive. On every Borel event, "
                        + "the probability difference from the density 2(1−z) on 0<z<1 is at most "
                        + "η+2/(3λ²). The condition ε≤ad² guarantees λ≥1 and bounds the error "
                        + "by η+2ε/(3ad²).")),
                    Paragraph(Text(
                          "Use the multiplier estimate at the same attaining depth pair that appears in "
                        + "the conditional law. The moving reference measure for v has density "
                        + "proportional to the positive part of 1−v²−λv on v>0. The physical conditional "
                        + "law for v differs from that reference by at most η on every Borel event. "
                        + "Dilation z=λv sends the moving reference to the law with density "
                        + "proportional to the positive part of 1−z−z²/λ² on z>0. "                        + "Its mass deficit against the triangular height before normalization is "
                        + "at most 1/(3λ²). The common lower measure gives the event bound after "
                        + "normalization, and the multiplier estimate gives λ⁻²≤ε/(ad²)."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactSlackDistribution")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactMultiplier")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactSublevelVolume"))
        ]));
}
