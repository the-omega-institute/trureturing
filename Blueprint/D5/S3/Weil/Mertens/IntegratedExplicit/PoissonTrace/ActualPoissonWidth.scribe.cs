using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace;

internal sealed class ActualPoissonWidthDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The complete centered zeta-zero trace has exact prime-two and prime-three responses at every positive Poisson width.",
        H("Exact prime responses at positive Poisson width"),
        Blocks(
            Describe.Lean(DescribeId.Create("poisson-trace"),
                DeclarationHandle.Create(Module + ".actualTrace"),
                H("The complete cosine trace"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At positive Poisson width eta, the trace Y(t) sums cos(gamma*t)/(eta^2+gamma^2) over "
                    + "all nontrivial zero occurrences, with gamma the imaginary part of each zero. "
                    + "The enumeration includes both signs and retains analytic multiplicities. "
                    + "The trace omits the overall Poisson gain."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("causal-poisson-ramp"),
                DeclarationHandle.Create(Module + ".clippedRamp"),
                H("The response at one activation lag"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At width eta and activation lag ell, the causal response is "
                    + "sinh(eta*max(0,t-ell))/eta. For eta>0 its value is zero through ell and "
                    + "its right derivative at ell exceeds the left derivative by one."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("poisson-prime-background"),
                DeclarationHandle.Create(Module + ".exists_background"),
                H("Two prime responses and one smooth background"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each real eta>0 there exists one real C-infinity background B on (0,log 4). "
                        + "At every t in that interval, Y(t) equals B(t) plus the causal ramps at log 2 "
                        + "and log 3 with respective coefficients log(2)/sqrt(2) and log(3)/sqrt(3). "
                        + "The interval contains both activation points. At width one, the ramp at p "
                        + "is sinh(max(0,t-log p)).")),
                    Paragraph(Text(
                        "The frozen declaration D5.S3.Zeros.GRH.riemannHypothesis puts every actual zero "
                        + "occurrence on the critical line. The existing width-one-half cosine identity "
                        + "therefore gives the arithmetic baseline K. Below log 4 the finite Mangoldt "
                        + "formula isolates the two ramps of width one half and a smooth function A.")),
                    Paragraph(Text(
                        "With r=eta^2, the difference D of the two spectral traces has weights "
                        + "(1/4-r)/((r+gamma^2)*(1/4+gamma^2)). These weights, and their products "
                        + "with gamma and gamma squared, have summable majorants. Two differentiations "
                        + "give D''-rD=(r-1/4)K. At each prime the two widths have equal values and equal one-sided first "
                        + "and second derivatives at activation, so their ramp difference is C2. "
                        + "Subtracting these differences gives B''-rB=A''-A/4. Induction on derivative "
                        + "order gives smoothness throughout the interval.")),
                    Paragraph(Text(
                        "The formula describes exact full-spectrum means after background calibration. "
                        + "A finite spectral cutoff or sampled instrument requires its own error estimates. "
                        + "The interval stops before the prime-square contribution at log 4."))),
                DescribeRole.Theorem))));
}
