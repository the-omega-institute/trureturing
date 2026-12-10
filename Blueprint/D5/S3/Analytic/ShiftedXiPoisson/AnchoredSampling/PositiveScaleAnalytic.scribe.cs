using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class PositiveScaleAnalyticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Analytic optimizer paths at positive scales",
        H("Both optimal ratios and the attained coefficient extend analytically"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-optimizers-analytic-at-positive-scale"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/PositiveScaleAnalytic.optimizer_analytic_at_positive"),
                H("An analytic triple agrees with the actual optima near each positive scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix three anchored readings with a common absolute error bound and multiplicity cap three. For every base scale in (0,1], an open real neighborhood supports three analytic functions. At every admissible scale in the neighborhood they give the unique interior cost minimizer, the unique interior minimizer of its extended gap quotient, and the attained quotient.")),
                    Paragraph(Text("The uniform gap bounds the attained quotient below by 64. Comparing the minimum with the diagonal value gives cost curvature at least 128. The quotient has strictly positive second derivative at its minimum. The two minimizers are separated, so the radial derivative of the quotient stationarity numerator is the quotient curvature times the cube of their signed distance. Both radial derivatives are nonzero.")),
                    Paragraph(Text("Two analytic implicit functions solve the stationary equations. Strict convexity identifies their values on the admissible scales. The ordinary cost denominators and the square-root argument have the required signs at the two interior base ratios. Separation makes the quotient along the branches analytic. The open neighborhood at unit scale extends through 1. Agreement with the inverse sampling model is asserted on (0,1]."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/PositiveScaleCurvature")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleAnalytic")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths"))
        ]));
}
