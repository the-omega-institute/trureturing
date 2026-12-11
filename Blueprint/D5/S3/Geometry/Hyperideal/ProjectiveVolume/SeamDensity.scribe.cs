using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class SeamDensityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projective seam Jacobian and physical volume density",
        H("Projective seam Jacobian and physical volume density"), Blocks(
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
                H("A positive projective denominator preserves the actual normalized timelike point"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The pulled-back Gram form gives exactly the normalized point in the source coordinates, transported by the original linear lift. The positive denominator keeps the time sheet rather than identifying the opposite hyperboloid ray."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-projective-seam-pullback-density"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.density_pullback"),
                H("The absolute Jacobian cancels the exact change in projective volume density"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The determinant of the congruent Gram form contributes the absolute linear determinant and the squared inverse timelike norm contributes the fourth power. The pointwise equality includes either orientation. A global change of variables, atlas assembly and Schlaefli hinge flux are not assumed or established here."))), DescribeRole.Theorem))));
}
