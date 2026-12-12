using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class SubcriticalSampleLocalizationDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Locate near-minimizing Hessian samples below the radial threshold",
        H("Scaled depths below the radial threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("subcritical-near-minimizers-localize"),
                DeclarationHandle.Create(Curvature + "SubcriticalSampleLocalization.subcritical_near_minimizers_localize"),
                H("Boundary half-gap and mean deficit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ solve the anchor radial equation. As ε tends to zero from above, "
                        + "let the cap c(ε) tend to ρ and eventually lie below it. Put δ=ρ/c−1 "
                        + "and assume ε/δ⁵ tends to zero. Use anchor weight 1 and gap weights "
                        + "εs and ε(1−s), with s eventually in [0,1].")),
                    Paragraph(Text(
                        "Take any eventually feasible path with depths 0<u<v≤1 and a Euclidean "
                        + "unit direction. Denote its normalized directional Hessian by H and the "
                        + "infimum over the same feasible set by Q. Write ℓ=(ε/δ)^(1/4). "
                        + "If (H−Q)/(δℓ) tends to zero, then (v−u)/(2ℓ) and "
                        + "(1−(u+v)/2)/ℓ both tend to (3b/(2D))^(1/4), where b is the "
                        + "inverse-cube coefficient and 2D is the slope A in the linked "
                        + "joint below-threshold value law.")),
                    Paragraph(Text(
                        "The radial secant bounds the mean deficit before feasibility bounds "
                        + "that deficit below by the half-gap. On the scale δℓ the resulting "
                        + "comparison keeps a positive multiple of the difference between these "
                        + "two rescaled coordinates. The inverse-cube gap penalty and the "
                        + "linear profile identify the limiting half-gap. The remaining radial "
                        + "term makes the two coordinates converge to the same value.")),
                    Paragraph(Text(
                        "This gives qualitative localization on the below-threshold scale. "
                        + "The upper depth has deficit o(ℓ), and the lower depth has deficit "
                        + "asymptotic to twice the limiting half-gap times ℓ."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "SubcriticalJointWeakGap")),
        ]));
}
