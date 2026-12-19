using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class PhysicalLatitudeSupplierDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical four-record matrices supply the Fourier latitude constraints",
        H("Physical four-record matrices supply the Fourier latitude constraints"), Blocks(
            Describe.Lean(DescribeId.Create("rt-physical-latitude"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.physical_matrix_supplies_latitude"),
                H("The literal calibrated matrix supplies all four scalar constraints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take Fourier quadratic forms of the unaveraged physical companion. Positivity and the true unit diagonal give nonnegative weights summing to one. The entrywise square of the actual two-spinor source Gram shifts these four forms with the three exact latitude coefficients. Testing the literal positive calibrated matrix at those four characters gives the sharp quotient relaxation's four scalar constraints, without any circulant assumption on the companion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-physical-fourier-twirl"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.twirl_physical_fourier"),
                H("The physical cyclic average has the same Fourier weights"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The simultaneous four-cycle average preserves Hermitian positivity and the unit diagonal. Its exact Fourier decomposition uses the same diagonal weights as the original matrix. This does not assert that a rank-two companion remains rank two after averaging."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-physical-calibration-twirl"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.calibrated_twirl"),
                H("Cyclic averaging commutes with physical calibration"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual source Gram squared, the identity, and the coherent all-ones matrix are fixed by simultaneous shifts. The physical calibration therefore commutes with averaging in this specified gauge. No stationarity or general recovery theorem is asserted."))), DescribeRole.Theorem))));
}
