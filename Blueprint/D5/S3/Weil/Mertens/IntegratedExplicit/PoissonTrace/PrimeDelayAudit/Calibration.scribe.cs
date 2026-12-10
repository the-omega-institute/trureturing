using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit;

internal sealed class CalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual prime-power slope ratios give the lag readings",
        H("Actual prime-power slope ratios give the lag readings"),
        Blocks(Describe.Lean(
            DescribeId.Create("actual-prime-slope-ratio"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Calibration.actual_pooled_prime_reading"),
            H("Actual prime-power slope ratios give the lag readings"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The same differentiable gain and the two separate differentiable backgrounds cancel from the normalized slope reading. The reference jump is nonzero."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("recover-finite-lag-law"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Calibration.recover_normalized_readings"),
            H("The finite lag reading has a unique input"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The actual normalized reading matrix is upper triangular with unit diagonal."))),
            DescribeRole.Theorem))));
}
