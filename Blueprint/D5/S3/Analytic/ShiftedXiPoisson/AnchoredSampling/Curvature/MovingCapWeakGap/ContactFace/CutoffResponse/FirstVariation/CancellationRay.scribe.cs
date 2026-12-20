using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class CancellationRayDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/CancellationRay";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cancelling approach to contact",
        H("The cancelling approach to contact"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-fixed-reference-cancellation-ray"),
                DeclarationHandle.Create(Module + ".moving_cap_fixed_reference_cancellation_ray"),
                H("Volume comparison along straight approaches above contact"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each root of the radial numerator, the closed coefficients satisfy 3/2 < Aₜ/(C₀k) < 38/25 and A_w < 0. The unique cancelling slope λ*=Aₜ/(−A_w) lies strictly above the contact slope W′(0).")),
                    Paragraph(Text("For each fixed slope λ > W′(0), put w=k+λt and d=w−W(t). For the actual signed disagreement volume at Q+t²E(m)+t⁴d²ℓ, the quotient V/(td³) eventually exceeds C₀ for λ<λ* and is smaller than C₀ for λ>λ*. At λ=λ* the difference is o(t). The comparisons and the remainder are uniform over every bounded cutoff interval and all attaining references with their face minima."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient"))
        ]));
}
