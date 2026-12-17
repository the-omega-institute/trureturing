using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation;

internal sealed class QuadraticCutoffDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The quadratic signed cutoff volume",
        H("The quadratic signed cutoff volume"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-cutoff-quadratic-expansion"),
                DeclarationHandle.Create(Module + ".actual_cutoff_quadratic_expansion"),
                H("Uniform quadratic expansion on a fixed contact ray"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a slope λ and set w=k+λt and d=w−W(t). In the local regime with t>0 and d>0, the normalized volume at cutoff Q+t²E(m)+t⁴d²ℓ is C₀+(Aₜ+λA_w)t+(B₀(λ)+16k√a ℓ/(G√H))t²+o(t²). For each fixed bounded interval of ℓ, the remainder is uniform over the interval, all attaining references and their face minima.")),
                    Paragraph(Text("At the stationary face, the nonzero second derivative in the minimized coordinate gives a smooth minimizing branch and a twice differentiable minimum. The radial root gives a polar integral over a fixed compact set. At the angular zeros the first variation of the mixed weight vanishes, so replacing its changing sign by the sign at contact incurs o(t²) error. The zero-cutoff coefficient is half the second time derivative of that fixed-sign integral along the smooth face level. The common-reference secant supplies the linear dependence on ℓ.")),
                    Paragraph(Text("For λ>W′(0), the gap is positive at sufficiently small times. At the cancelling slope the linear term vanishes. The value and sign of the remaining zero-cutoff coefficient require evaluation of the second derivative."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecantRate"))
        ]));
}
