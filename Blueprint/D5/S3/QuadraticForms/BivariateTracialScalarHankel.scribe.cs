using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;
internal sealed class BivariateTracialScalarHankelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "BivariateTracialScalarHankel", H("Finite scalar Hankel spectral representation"), Blocks(
            Paragraph(Text("Native exact three-point scalar residual representation for the bivariate quartic involution compression. This closes the scalar measure extension; full global block atom assembly is not asserted here.")),
            Describe.Lean(DescribeId.Create("self-adjoint-extension"),
                DeclarationHandle.Create("D5/S3/QuadraticForms/BivariateTracialScalarHankel.selfAdjoint_extension"),
                H("selfAdjoint extension"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Explicit symmetric extension of the two-column partial shift with positive definite Gram."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("spectral-moments"),
                DeclarationHandle.Create("D5/S3/QuadraticForms/BivariateTracialScalarHankel.spectral_moments"),
                H("spectral moments"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finite nonnegative spectral weights realizing all matrix power moments."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalar-hankel-measure"),
                DeclarationHandle.Create("D5/S3/QuadraticForms/BivariateTracialScalarHankel.scalar_hankel_measure"),
                H("scalar hankel measure"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every PSD order-three scalar Hankel with PD leading block has a nonnegative three-point measure through degree four."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalar-point-measure"),
                DeclarationHandle.Create("D5/S3/QuadraticForms/BivariateTracialScalarHankel.scalar_point_measure"),
                H("scalar point measure"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Degenerate one-point measure represented in three slots."))), DescribeRole.Theorem)
        )));
}
