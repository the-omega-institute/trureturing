using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class ActualBornAdjugateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recover the full adjugate from actual Born spinors",
        H("Recover the full adjugate from actual Born spinors"), Blocks(
            Describe.Lean(DescribeId.Create("mub-actual-born-adjugate-null"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/ActualBornAdjugate.actualRankThreeKernelAxis"),
                H("An actual rank-three Born Gram has the signed-minor null-axis supplier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full adjugate is an outer product, so matched diagonal cofactors test actual squared null coordinates. Normalization does not force equality."))), DescribeRole.Theorem))));
}
