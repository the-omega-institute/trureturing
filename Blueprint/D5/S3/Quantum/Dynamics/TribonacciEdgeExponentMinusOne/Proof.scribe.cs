using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne;

internal sealed class TribonacciProofDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace exclusion for intermediate run counts",
        H("Trace exclusion for intermediate run counts"), Blocks(
            Describe.Lean(DescribeId.Create("tribonacci-proof-support"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Proof.middle_runs"),
                H("Trace exclusion for intermediate run counts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the cubic root in (1, 2), a list of two to five positive pairs of run lengths avoids the stated trace. The exact box scans are interpreted using the analytic strict and weak comparisons."))), DescribeRole.Theorem))));
}
