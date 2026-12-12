using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class FiniteOffsetLocalizationDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Locate the depths of near-minimizing Hessian samples",
        H("Scaled depth localization at a finite cap offset"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-offset-near-minimizers-localize"),
                DeclarationHandle.Create(Curvature + "FiniteOffsetLocalization.finite_offset_near_minimizers_localize"),
                H("Finite-offset localization of the half-gap and mean"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ be a root of the anchor radial numerator and let "
                        + "(1−ρ/c(t))/t tend to a finite w as t decreases to zero. "
                        + "Use anchor weight 1 and gap weights t⁵s(t) and t⁵(1−s(t)), "
                        + "with s(t) eventually in [0,1]. Let H be the weighted line Hessian "
                        + "and Q its infimum over the capped, ordered depths and unit directions.")),
                    Paragraph(Text(
                        "Take any eventually feasible sample p(t) with ordered depths u(t), v(t) "
                        + "whose excess (H(t,p(t))−Q(t))/t² tends to zero. Its scaled half-gap "
                        + "y(t)=(v(t)−u(t))/(2t) tends to the unique positive optimizer z(w) of the "
                        + "centered scalar profile. Its scaled mean deficit "
                        + "r(t)=(1−(u(t)+v(t))/2)/t tends to max(w,z(w)). The coefficients "
                        + "A, b and D are evaluated at cap ρ and depth 1 as in the finite-offset value law.")),
                    Paragraph(Text(
                        "The finite-offset value law fixes the limiting scaled sample value. "
                        + "The pure anchor lower bound and nonnegative penalties first localize the "
                        + "unscaled depths. The pointwise lower estimate then bounds y and r from "
                        + "above and keeps y positive uniformly, using the inverse-cube term. "
                        + "These bounds control the errors from replacing the coefficients by their limits. "
                        + "The scalar quadratic gap and the squared distance to the radial projection "
                        + "onto [y,∞) force both scaled limits.")),
                    Paragraph(Text(
                        "The convergence is qualitative for every finite offset, including w=z(w), "
                        + "where the radial constraint changes activity. Uniform rates and infinite "
                        + "offsets require further estimates."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "MovingCapWeakGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "ProfileHalfGap")),
        ]));
}
