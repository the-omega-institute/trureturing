using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class SignedMassMellinDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mellin scaling for a finite signed mass profile.",
        H("Signed mass moments from a Mellin integral"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-mass-mellin"),
                DeclarationHandle.Create("D5/S3/Analysis/SignedMassMellin.signed_mass_mellin"),
                H("The Mellin integral detects a positive signed mass moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a real profile that vanishes at zero, finitely many nonnegative thresholds, signed real weights and a positive real exponent. If the weighted profile at unit threshold is integrable on the positive half-line, the finite signed profile is also integrable after weighting. Its integral equals the unit-threshold integral times the signed power moment.")),
                    Paragraph(Text("Dilation of the positive integration variable gives the power of each positive threshold. The zero threshold contributes zero. A positive normalizer and a continuous signed profile that is nonnegative everywhere and positive somewhere then give a strictly positive moment.")),
                    Paragraph(Text("The radiation tensor-cut calculation consumes this sign implication at exponent five quarters after subtracting its two matched mass moments. [Accepted radiation experiment](https://github.com/the-omega-institute/trureturing-experiments/blob/5c0c92dad3888cf5bae7479e0ccbd21011a43c5e/experiments/quantum-geometry/radiation-spectral-dust/README.md#a-mellin-identity-fixes-the-sign)"))),
                DescribeRole.Theorem)), []));
}
