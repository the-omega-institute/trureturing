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
                Blocks(Paragraph(Text("Within each child, the selected items form a prefix. The common cutoff supports every individual prefix cost with an affine term. Those terms cancel exactly over any competing allocation with the same total number of conjugate pairs. Finite capacities use only marginal indices within the selected and competing prefixes."))), DescribeRole.Theorem))))));
}
