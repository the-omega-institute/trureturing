using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class ActualBornAdjugateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recover the full adjugate from actual Born spinors",
        H("Recover the full adjugate from actual Born spinors"), Blocks(
            Describe.Lean(DescribeId.Create("mub-actual-born-adjugate-null"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/ActualBornAdjugate.actualRankThreeKernelAxis"),
                H("The signed minors give the actual Born Gram adjugate and its exact null line"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start with four normalized complex spinors. Injectivity of the transposed real Bloch map makes the alternating deleted minors a nonzero axis. The Born Gram is the real Bloch Gram, its kernel is exactly the multiples of the axis and its full adjugate is the outer product of the axis with itself. The nonzero deleted minor follows by extending the independent Bloch rows to an invertible square frame and expanding its determinant along the added row."))), DescribeRole.Theorem))));
}
