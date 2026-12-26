using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPWeightedOwnerBudgetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPWeightedOwnerBudget", H("Actual finite weighted raw branching"), Blocks(
            Describe.Lean(DescribeId.Create("actual-owner-baseline"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPWeightedOwnerBudget.checked_baseline"),
                H("One exact narrow baseline per owner"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each physical owner row sums the exact cached narrow raw-coordinate weights once. The actual route balance consumes this as its common baseline."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-weighted-owner-arithmetic"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPWeightedOwnerBudget.allActual"),
                H("Strict weighted owner arithmetic"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every incoming occurrence in the literal owner fiber satisfies the exact positive-weight, fresh-wide-pair and strict integer weighted cost inequalities. These finite facts are consumed by the final physical route certificate; no full geometric or infinite result is claimed."))), DescribeRole.Theorem))));
}
