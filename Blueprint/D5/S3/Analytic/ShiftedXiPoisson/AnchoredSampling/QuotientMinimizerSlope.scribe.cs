using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class QuotientMinimizerSlopeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First-order motion of the quotient minimizer at zero scale",
        H("The right slope of the quotient-minimizing ratio"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-quotient-minimizer-right-slope"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/QuotientMinimizerSlope.quotient_minimizer_right_slope"),
                H("The quotient-minimizing ratio moves with right slope (2√3−3)/81"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix three anchored readings with a common absolute error bound and multiplicity cap three. At each scale 0 < t ≤ 1, let a(t) be any minimizer of the normalized cost on (0,1). Let b(t) be any minimizer on that interval of its extended quadratic gap quotient about a(t). As t tends to zero from above, (b(t) − 1/√3)/t tends to (2√3−3)/81.")),
                    Paragraph(Text("The two limiting ratios are separated, so the quotient stationarity equation uses its off-diagonal form at all sufficiently small positive scales. Its endpoint numerator factors as the difference from 1/√3 times a factor that has a nonzero limit there. Rationalizing the difference of radial cost derivatives and using the known slope of a(t) gives the limit of the remaining perturbation after division by t. Dividing the stationary identity by the endpoint factor gives the stated slope.")),
                    Paragraph(Text("The inverse sampling design uses positive scales. The limiting ratio and derivative describe the approach to the analytic endpoint."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingZeroGap")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitCertificate")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleSlope"))
        ]));
}
