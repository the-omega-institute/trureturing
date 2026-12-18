using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CFMPHessianTargetBallDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full-turn target ball from shared-length stiffness",
        H("Full-turn target ball from shared-length stiffness"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-stiffness-gradient-target-range"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.target_in_gradient_range"),
                H("Radial stiffness supplies a full ball of curvature targets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Minimize the shifted co-volume on a compact length ball. At a boundary minimizer the inward directional derivative is nonnegative, but the certified radial stiffness dominates the target perturbation and forces this derivative to be negative. The remaining interior minimizer has the requested gradient."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-stiffness-inverse-gradient-stability"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.inverse_gradient_lipschitz"),
                H("Strong monotonicity controls the length reconstruction error"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integrating a uniform Hessian lower bound along a straight length segment gives the strong monotonicity hypothesis. The Lean implication then gives uniqueness and an inverse Lipschitz estimate on the certified domain."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-stiffness-positive-pivot"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.positive_pivot_shift"),
                H("The Schur step preserves nonnegative quadratic forms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rational interval program uses this completion of squares for each successive positive pivot. The program itself and its geometric interpretation are separate replay and written evidence, not Lean-checked applications."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-stiffness-actual-carrier-target-margins"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.target_box_margins"),
                H("Exact margins for the fixed physical carrier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the fixed 160-cell carrier the outward interval LDL replay supplies stiffness 4394/1024 throughout the cosh cube of radius 1/2400. Using the separately certified full-turn root, the length ball of radius 1/3850 is inside that cube. The 25 independent target angles may each vary by at most 1/4500 radians. This is a fixed-carrier result; general CFMP is not claimed."))), DescribeRole.Theorem))));
}
