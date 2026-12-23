using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne;

internal sealed class TribonacciCertificate6Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The closed scan for 6 runs",
        H("The closed scan for 6 runs"), Blocks(
            Describe.Lean(DescribeId.Create("tribonacci-certificate6-support"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate6.certificate_6_0"),
                H("The closed scan for 6 runs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The kernel verifies that the integer scan returns true with fuel 128 on the full 6-entry box. The scan soundness theorem interprets the result for the actual trace predicate."))), DescribeRole.Theorem))));
}
