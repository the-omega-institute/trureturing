using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class LaboratoryDynamicsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each laboratory step conjugates by the native beat, dephases in the fixed axis frame, then squares and trace-normalizes. The accumulated beat carries the co-moving trajectory to this fixed basis.",
        H("Critical purity in the fixed laboratory basis"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixedframeorbit-eq"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryDynamics.fixedFrameOrbit_eq"),
                H("Exact conjugacy at each time"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every gate stream, every real initial matrix and each natural time, the laboratory iterate equals the chronological transport of the corresponding co-moving iterate. The co-moving row uses the inverse product through the gate just applied."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("critical-fixedframe-trace-purity"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryDynamics.critical_fixedFrame_trace_purity"),
                H("Almost-sure purity of the fixed-basis density"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each fixed nonzero signed vector of squared radius at most one, almost every infinite uniform gate stream has the following property simultaneously for all six row and column preparations. The fixed-basis matrix has trace one at every time. Its trace purity has lower limit one quarter and upper limit one half, and the average purity over the first n times tends to one quarter."))), DescribeRole.Theorem))));
}
