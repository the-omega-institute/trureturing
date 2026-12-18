using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class InertIndexMarginalsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common cutoff certifies minimum cost for finite marginal prefixes",
        H("A common cutoff certifies minimum cost for finite marginal prefixes"), Blocks(
            Describe.Lean(DescribeId.Create("wss-marginal-prefix-optimum"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexMarginals.merged_prefix_minimum"),
                H("One cutoff certifies the minimum over every compatible allocation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take two allocations with the same total prefix length over the finite set of children. Each selected entry is at most the common cutoff, and each entry added by a competing prefix is at least that cutoff. The cutoff terms cancel in the summed cost comparison. For finite streams the compared prefixes lie within their respective capacities."))), DescribeRole.Theorem))));
}
