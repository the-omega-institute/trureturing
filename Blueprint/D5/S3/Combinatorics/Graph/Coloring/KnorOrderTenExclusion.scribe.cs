using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class KnorOrderTenExclusionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every connected simple cubic graph on ten vertices with ordinary strong chromatic index six is strongly six-list edge-colorable.",
        H("The order-ten exclusion"),
        Blocks(
            Describe.Lean(DescribeId.Create("survivor-fin14-colorable"),
                DeclarationHandle.Create(Prefix + "survivor_fin14_colorable"),
                H("Coloring six-lists on the surviving conflict graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every six-element list assignment in the common fourteen-color palette has a proper coloring. A color common to a triangle can be preassigned on its three compatible edges. With empty triangle intersections and disjoint lists on consecutive exterior edges, a Hall argument supplies a coloring. In the remaining case, modular coefficient certificates either give an extension after precoloring or bound the supports of the remaining colors, allowing Hall's theorem to finish."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("order-ten-exclusion"),
                DeclarationHandle.Create(Prefix + "orderTen_exclusion"),
                H("Excluding the strong list gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The index-six classification leaves one conflict graph to consider. The Small Pot Lemma reduces its strong six-list colorability to the fourteen-color palette. Hence no graph of this order has the strong list gap in Knor and Škrekovski's minimum-order question. <https://arxiv.org/abs/2612.27530v1>"))),
                DescribeRole.Theorem))));
}
