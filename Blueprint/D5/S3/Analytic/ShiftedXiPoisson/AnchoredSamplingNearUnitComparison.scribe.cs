using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingNearUnitComparisonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp gap coefficient on an explicit scale interval",
        H("Strict comparison with unit scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("near-unit-gap-strict-comparison"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitComparison.near_unit_gap_strict_comparison"),
                H("Strict comparison with unit scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In the original anchored three-reading design with common absolute error and multiplicity cap three, let a(t) minimize the normalized cost and b(t) minimize its extended quadratic-gap quotient. For every t in [9999/10000, 1), the attained quotient at t is strictly larger than its value at 1.")),
                    Paragraph(Text("The signed radial test values and strict convexity enclose the actual minimizing ratios. Hold b(t) fixed while varying the scale u from t to 1. The cost minimizer is locally differentiable by positive curvature, and its stationary radial derivative vanishes. The negative scale derivative of the fixed-ratio quotient gives k(1) ≤ Q₁(b(t)) < Qₜ(b(t)) = k(t).")),
                    Paragraph(Text("The earlier scale-dependent lower bound still applies at small scales. A comparison on the intermediate scales outside these bounds remains open."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitCertificate"))
        ]));
}
