using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class QuadraticCutoffSmoothnessDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffSmoothness";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A vanishing density at either cutoff makes the quadratic envelope twice continuously differentiable at the transition.",
        H("Smoothness at the quadratic removal cutoff"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-cutoff-boundary-smoothness"),
            DeclarationHandle.Create(Gid + ".quadratic_cutoff_boundary_smoothness"),
            H("The two cutoff densities determine local second-order smoothness"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "On [−1,1], use the quadratic readout −t² and a cap with continuous "
                    + "nonnegative Lebesgue density f. Fix an interior upper cutoff r and the "
                    + "budget B equal to the cap mass of (r,1]. The envelope is twice continuously "
                    + "differentiable on a neighborhood of b = 1−r exactly when f(−1)f(r)=0. "
                    + "When that product is zero, the second derivative at b is B/2.")),
                Paragraph(Text(
                    "Write the sum of the two cutoffs as the negative slope and keep their central "
                    + "cap mass fixed. Moving either cutoff by the full change of this sum brackets "
                    + "the target mass. The intermediate value theorem provides cutoffs whose "
                    + "individual displacements are bounded by the change of the sum, including "
                    + "when an interval of the density vanishes.")),
                Paragraph(Text(
                    "The two tail mass changes agree in magnitude. Their first-order response "
                    + "uses the product of the two endpoint densities divided by their sum, "
                    + "with value zero when both are zero. A clipped lower cutoff can have "
                    + "different one-sided densities. If the upper cutoff shares the fixed "
                    + "right-tail mass at a zero of f, its density is also zero, so the first "
                    + "moment has a continuous derivative through the transition. The positive "
                    + "upper-density case supplies the unequal one-sided curvatures when the "
                    + "product is positive.")),
                Paragraph(Text(
                    "For f(t)=t² and r=0, the budget is 1/3 and the curvature is 1/6. "
                    + "For f(t)=max(|t|−1/2,0) and r=0, the budget is 1/8 and the curvature is 1/16."))),
            DescribeRole.Theorem))));
}
