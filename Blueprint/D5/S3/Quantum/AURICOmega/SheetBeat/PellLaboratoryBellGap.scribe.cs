using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellLaboratoryBellGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The readout starts from the fixed trace-one Pell seed and uses one retention throughout the native history.",
        H("Strict laboratory Bell gap for a finite Pell history"),
        Blocks(Describe.Lean(
            DescribeId.Create("score-gap"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.score_gap"),
            H("A positive gap for all histories below full retention"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For each fixed retention below one, the trace weight in the Bell kernel bounds the nonempty histories. The empty history has score 14/5. The smaller of those two gaps applies to all finite histories."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("score-lt-endpoint"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.score_lt_endpoint"),
            H("Strict gap for each history on the closed retention interval"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("With full retention, the absolute score has a rational value. The Bell spectral endpoint is irrational. Each finite history therefore has strict inequality at full retention as well."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("full-retention-score-bound"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.full_retention_score_bound"),
            H("Sharp laboratory bound at full retention"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("At full retention, every native history stays in a finite orbit of trace-one rank-one projectors. Their Bell scores have absolute value at most 14/5. The empty history attains that value."))),
            DescribeRole.Theorem))));
}
