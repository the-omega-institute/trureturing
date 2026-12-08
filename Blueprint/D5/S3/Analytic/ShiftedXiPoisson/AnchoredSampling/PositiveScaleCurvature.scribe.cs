using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class PositiveScaleCurvatureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Curvature of the extended quadratic gap quotient",
        H("A positive integral gives the quotient curvature"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-gap-positive-scale-curvature"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/PositiveScaleCurvature.gap_quotient_curvature"),
                H("The extended quotient has strictly positive second derivative"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix three anchored readings with a common absolute error bound and multiplicity cap three. Let F be the normalized cost at a scale 0 < t ≤ 1, and choose a stationary anchor a in (0,1). At every r in (0,1), the second derivative of the extended gap quotient equals the integral over 0 ≤ s ≤ 1 of s²(1 − s) times the fourth derivative of F at a + s(r − a). That integral is strictly positive.")),
                    Paragraph(Text("The stationary anchor gives the integral representation of the quotient with weight 1 − s. A nonstationary anchor leaves F′(a)/(r − a) in the quotient and prevents a continuous diagonal extension. A compact interval in (0,1) contains all affine arguments for nearby r, so the differentiated integrands admit uniform bounds. The two differentiations each contribute one factor of s. The integrand is nonnegative on the integration interval and strictly positive at its midpoint. When r = a the affine argument is constant and the weight integrates to 1/12.")),
                    Paragraph(Text("The result includes the diagonal value of the continuously extended quotient and applies at the actual interior cost minimizer. It also establishes nonzero second derivative at the quotient minimum on every admissible positive scale."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient"))
        ]));
}
