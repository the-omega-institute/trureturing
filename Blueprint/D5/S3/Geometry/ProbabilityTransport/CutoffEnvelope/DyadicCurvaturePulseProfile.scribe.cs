using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class DyadicCurvaturePulseProfileDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/DyadicCurvaturePulseProfile";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Disjoint dyadic pulses prescribe the normalized pointwise cluster interval while preserving the quadratic primitive.",
        H("Positive dyadic pulse profiles with a cubic primitive error bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dyadic-curvature-pulse-profile"),
                DeclarationHandle.Create(Gid + ".dyadic_curvature_pulse_profile"),
                H("Prescribed closed cluster interval and uniform primitive bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For 0 ≤ l ≤ 1/4 ≤ u, there are profiles g and k on the reals with g continuous, g(0) = 0, "
                        + "g strictly positive for positive inputs, and g(t) = 4tk(t). The values of k belong to [l,u]. "
                        + "Its cluster set as t decreases to zero is exactly [l,u]. For every t > 0, the absolute "
                        + "difference between the integral of g from 0 to t and t²/2 is at most 16u(8/7)⁴t³.")),
                    Paragraph(Text(
                        "Use centers aₙ = 2⁻ⁿ⁻³ for n = 0,1,2,… and half-widths aₙ². The resulting closed intervals "
                        + "are disjoint. Interpolate between the baseline 1/4 at both ends and the center height u "
                        + "for even n, and l + (1/4−l)/(n+2) for odd n. The positive heights include the case l = 0. "
                        + "The two center subsequences and continuity on the positive axis give the entire cluster interval. "
                        + "A pulse contributing to the primitive on [0,t] has aₙ ≤ (8/7)t. "
                        + "The integral norm of the weighted pulse is at most 16u aₙ³. The summable geometric tail "
                        + "gives the uniform error estimate and justifies exchanging the integral and the sum."))),
                DescribeRole.Theorem))));
}
