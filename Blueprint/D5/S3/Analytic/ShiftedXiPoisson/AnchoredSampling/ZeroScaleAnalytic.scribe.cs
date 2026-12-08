using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class ZeroScaleAnalyticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Analytic optimizer paths at zero scale",
        H("The two optimal ratios and the attained gap extend analytically at zero"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-optimizers-analytic-at-zero"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleAnalytic.optimizer_analytic_at_zero"),
                H("Analytic extensions agree with the actual minimizing selections"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("There are real functions A, B and K analytic at zero with respective values 2/3, 1/√3 and 81/2 + 27√3. At every sufficiently small scale 0 < t ≤ 1, the pair (A(t), B(t)) is the unique pair of ratios in (0,1) for which the second ratio minimizes the extended quadratic gap quotient about the first. The attained value is K(t).")),
                    Paragraph(Text("The quotient minimum gives a quadratic lower bound for the normalized cost, with equality at the anchor. Subtracting that quadratic leaves a function minimized at the interior anchor. The quadratic derivative vanishes there, so strict convexity of the cost identifies the anchor as its minimizer. Interior ratios allow ordinary stationarity, and attainment of the quotient minimum supplies the lower bound and identifies the attained value. The endpoint curvatures of the cost at 2/3 and the quotient at 1/√3 are 729/4 and 243(2 + √3). The stationarity equations therefore admit two successive analytic implicit functions. The positive-scale ratios tend to the indicated endpoints and satisfy those equations, so local uniqueness identifies both branches. Their separation gives an analytic off-diagonal quotient for K.")),
                    Paragraph(Text("The power series describe the original minimizing selections near zero. The three-reading inverse sampling model, with a common error bound and multiplicity cap three, uses positive scales."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingZeroGap")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleSlope")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleQuadratic"))
        ]));
}
