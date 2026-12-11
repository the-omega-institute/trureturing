using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPProjectiveVolumeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projective volume of a polar-clipped hyperideal cell",
        H("Projective volume of a polar-clipped hyperideal cell"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-physical-polar-timelike-margin"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.timelike_margin"),
                H("The literal polar inequalities uniformly exclude ideal directions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose the largest and second-largest barycentric coordinates. The first polar inequality forces a quantitative lower bound on the second coordinate. The sum of their two polar evaluations is strictly negative, giving an explicit global margin from the light cone, without angle or realization hypotheses."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-physical-projective-metric-determinant"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.polar_chart"),
                H("The corrected slice metric has the physical Gram determinant"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal basis consists of the affine ray and three coordinate differences, so its determinant has absolute value one. Schur elimination of the ray gives the determinant of the normalized hyperboloid metric, whose square root is the physical cell density. This endpoint concerns the metric matrix, not global integration or the fixed-carrier quotient atlas."))), DescribeRole.Theorem))));
}
