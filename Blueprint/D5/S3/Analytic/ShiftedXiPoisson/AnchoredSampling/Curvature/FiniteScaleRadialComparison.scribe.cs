using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class FiniteScaleRadialComparisonDocument : IScribeDocumentDefinition
{
    private const string Curvature = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-scale radial comparison across the moving cap",
        H("Relative error of the radial term"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-scale-radial-comparison"),
                DeclarationHandle.Create(Curvature + "FiniteScaleRadialComparison.finite_scale_radial_comparison"),
                H("A linear relative error for the centered radial term"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ in (0,1) be the anchor radial root. For 0<c<1 and 0<m≤1, "
                        + "set d=ρ/c, z=min(1,d), and R=(m−d)²−(z−d)²≥0. Let "
                        + "D=ρ(76−106ρ+72ρ²)/(4(1−ρ)²). Near (c,m)=(ρ,1), "
                        + "the difference of diagonal curvatures at m and z differs from DR "
                        + "by at most C(|c−ρ|+1−m)R for a constant C.")),
                    Paragraph(Text(
                        "The radial derivative factors into x−d and a smooth coefficient. "
                        + "Cauchy’s mean value theorem compares the difference of curvatures "
                        + "to the difference of centered squares directly. A Lipschitz bound "
                        + "on the common coefficient gives the linear error estimate.")),
                    Paragraph(Text(
                        "The estimate applies on both sides of the cap threshold and also "
                        + "when the sample mean equals z. It controls the radial part of "
                        + "the finite-scale Hessian comparison. The gap and direction terms "
                        + "and the recovery comparison for the infimum need their own bounds."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "SubcriticalJointWeakGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapAnchorRadial"))
        ]));
}
