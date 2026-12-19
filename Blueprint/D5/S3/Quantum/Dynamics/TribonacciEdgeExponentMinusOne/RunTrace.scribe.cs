using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne;

internal sealed class TribonacciRunTraceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic trace transfer to every mixed word",
        H("Cyclic trace transfer to every mixed word"), Blocks(
            Describe.Lean(DescribeId.Create("tribonacci-runtrace-support"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/RunTrace.raw_trace_mixed_exclusion"),
                H("Cyclic trace transfer to every mixed word"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Once the exclusion holds for every nonempty list of positive run pairs, cyclic trace invariance transfers it to a Boolean list containing both letters."))), DescribeRole.Theorem))));
}
