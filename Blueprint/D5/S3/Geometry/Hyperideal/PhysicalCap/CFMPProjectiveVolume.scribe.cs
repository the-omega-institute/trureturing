using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPProjectiveVolumeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Polar-cut denominator margin and slice determinant",
        H("Polar-cut denominator margin and slice determinant"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-physical-polar-timelike-margin"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.timelike_margin"),
                H("The polar inequalities give a positive uniform normalization margin"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose the largest and second-largest barycentric coordinates. The first polar inequality forces a quantitative lower bound on the second coordinate. The sum of their two polar evaluations is strictly negative, giving the bound ε/(48R) for the negative quadratic form."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-physical-projective-metric-determinant"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.polar_chart"),
                H("The normalized slice determinant is −det(G)/h⁴"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal basis consists of the affine ray and three coordinate differences, so its determinant has absolute value one. With h equal to the negative Gram square, Schur elimination gives the determinant identity. Interpreting its square root as a hyperbolic volume density requires the Lorentzian signature and the hyperboloid sheet of the geometric model."))), DescribeRole.Theorem))));
}
