using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class SeamDensityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projective seam Jacobian and scalar density transport",
        H("Projective seam Jacobian and scalar density transport"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-projective-seam-analytic-jacobian"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.fderiv_eq_jacobian"),
                H("The explicit fractional-linear Jacobian is the actual Frechet derivative"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the nonzero-denominator chart the map is differentiable. The quotient rule on every affine line determines the action of its Frechet derivative on every tangent vector."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-projective-seam-jacobian-determinant"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.jacobian_det"),
                H("The oriented seam Jacobian has the fourth-power projective denominator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both affine ray-and-tangent bases have determinant minus one. In these bases the linear lift is block triangular. Its ray factor and the three tangent normalization factors supply the exact fourth power."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-projective-seam-same-timelike-point"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.normalized_point"),
                H("Positive projective denominator and normalization energy give equality of normalized rays"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive normalization energy and positive denominator, the normalized projective target ray equals the linear image of the normalized source ray."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-projective-seam-pullback-density"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.density_pullback"),
                H("The absolute Jacobian cancels the change in the scalar density formula"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The identity uses a nonsingular lift and nonzero projective denominator and normalization energy. The Gram determinant gives the absolute linear determinant and the squared inverse energy gives the fourth power. A hyperbolic volume interpretation requires a Lorentzian form of signature (3,1) and charts on the chosen time sheet."))), DescribeRole.Theorem))));
}
