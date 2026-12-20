using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne;

internal sealed class TribonacciCertificate8Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The closed scan for 8 runs",
        H("The closed scan for 8 runs"), Blocks(
            Describe.Lean(DescribeId.Create("tribonacci-certificate8-support"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate8.certificate_8_0"),
                H("The closed scan for 8 runs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The kernel verifies that the integer scan returns true with fuel 128 on the full 8-entry box. The scan soundness theorem interprets the result for the actual trace predicate."))), DescribeRole.Theorem))));
}
