using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne;

internal sealed class TribonacciCheckerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Soundness of the integer box scan",
        H("Soundness of the integer box scan"), Blocks(
            Describe.Lean(DescribeId.Create("tribonacci-checker-support"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Checker.scan_sound"),
                H("Soundness of the integer box scan"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A true scan result proves the target predicate for all natural lists inside the box once the three terminal cases are supplied. The proof checks that each split covers the original box."))), DescribeRole.Theorem))));
}
