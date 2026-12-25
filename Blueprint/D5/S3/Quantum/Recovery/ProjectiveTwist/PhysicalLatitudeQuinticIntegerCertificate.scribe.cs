using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class PhysicalLatitudeQuinticIntegerCertificateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact integer coefficient certificates for the original quintic chart",
        H("Exact integer coefficient certificates for the original quintic chart"), Blocks(
            Describe.Lean(DescribeId.Create("rt-quintic-integer-q-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeQuinticIntegerCertificate.q_factor_certificate"),
                H("Exact mass polynomial factor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Q equals one plus s times the exact Horner tail. Integer convolution is checked by ordinary kernel decision and transported by the real Horner evaluation laws. The original physical PSD assembly consumes this identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quintic-integer-k-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeQuinticIntegerCertificate.k_factor_certificate"),
                H("Exact leading Schur block factor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("K0 equals one plus s times the exact Horner tail. Integer convolution is checked by ordinary kernel decision and transported by the real Horner evaluation laws. The original physical PSD assembly consumes this identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quintic-integer-dk-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeQuinticIntegerCertificate.dk_factor_certificate"),
                H("Exact determinant cubic factor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The high-block determinant factors as s cubed times its explicitly certified residual. Integer convolution is checked by ordinary kernel decision and transported by the real Horner evaluation laws. The original physical PSD assembly consumes this identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quintic-integer-n0-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeQuinticIntegerCertificate.n0_factor_certificate"),
                H("Exact first diagonal numerator factor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cleared first Schur numerator has leading coefficient one half at degree eight. Integer convolution is checked by ordinary kernel decision and transported by the real Horner evaluation laws. The original physical PSD assembly consumes this identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quintic-integer-n2-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeQuinticIntegerCertificate.n2_factor_certificate"),
                H("Exact second diagonal numerator factor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cleared second Schur numerator has leading coefficient seven sixteenths at degree eight. Integer convolution is checked by ordinary kernel decision and transported by the real Horner evaluation laws. The original physical PSD assembly consumes this identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quintic-integer-n1-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeQuinticIntegerCertificate.n1_factor_certificate"),
                H("Exact mixed numerator factor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cleared mixed Schur numerator has leading coefficient minus 113/256 at degree eight. Integer convolution is checked by ordinary kernel decision and transported by the real Horner evaluation laws. The original physical PSD assembly consumes this identity."))), DescribeRole.Theorem))));
}
