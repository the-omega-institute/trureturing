using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class KramersSignedCrossSpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "KramersSignedCrossSpectrum", H("Gauge-free signed third-edge cross-spectrum identity"), Blocks(
            Paragraph(Text("The native algebra verifies the perpendicular offset extraction and the exact signed covariance product. Its attachment to the actual oriented profile chart and the tournament search restriction is separately proved; no cap region exclusion follows without a complete exact checker.")),
            Describe.Lean(DescribeId.Create("perpendicular-offset-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersSignedCrossSpectrum.perpendicular_offset_factor"),
                H("perpendicular offset factor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The direction-product subtraction extracts exactly twelve times the perpendicular complex affine-line offset."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-cross-spectrum"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersSignedCrossSpectrum.signed_cross_spectrum"),
                H("signed cross spectrum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The gauge-free centered Fourier cross-spectrum times the two perpendicular offset factors has real part exactly 1728 times the two offset magnitudes times signed covariance, including zeros."))), DescribeRole.Theorem))));
}
