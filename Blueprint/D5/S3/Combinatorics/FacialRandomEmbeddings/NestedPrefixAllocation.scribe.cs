using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class NestedPrefixAllocationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Constructive nested prefix allocation", H("Constructive nested prefix allocation"), Blocks(
            Describe.Lean(DescribeId.Create("nested-prefix-supply-suffices"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/NestedPrefixAllocation.nested_prefix_supply_suffices"),
                H("Cumulative interval overlap constructs an ordered supply allocation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If every cumulative demand is at most the corresponding cumulative supply, the rational overlaps of cumulative interval partitions give nonnegative allocation only from a size to an equal or larger size. Each target demand is filled exactly except for the final target, which receives all unused supply. The proof telescopes row and column overlap sums, rather than assuming a network flow theorem."))), DescribeRole.Theorem))));
}
