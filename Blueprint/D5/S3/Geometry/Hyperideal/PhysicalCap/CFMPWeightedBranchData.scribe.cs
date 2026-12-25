using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPWeightedBranchDataDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPWeightedBranchData", H("Actual finite weighted raw branching"), Blocks(
            Describe.Lean(DescribeId.Create("actual-owner-stars"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPWeightedBranchData.starInfo"),
                H("Actual owner occurrence sets"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal owner fiber is a duplicate-free list of valid six-slot codes. The weighted branch assembly consumes this fact, ensuring that its numerical budget counts physical occurrences exactly once."))), DescribeRole.Theorem))));
}
