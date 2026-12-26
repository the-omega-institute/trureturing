using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPWeightedBranchSecondHalfDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPWeightedBranchSecondHalf", H("Actual finite weighted raw branching"), Blocks(
            Describe.Lean(DescribeId.Create("actual-tile-costs"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPWeightedBranchSecondHalf.tile_costs"),
                H("Second physical half"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the second eighty cells of the doubled physical carrier, each selected slot has exact cached wide and narrow child sums, and the selected narrow H pair is a disjoint opposite pair. The final weighted branch theorem consumes these exact checks."))), DescribeRole.Theorem))));
}
