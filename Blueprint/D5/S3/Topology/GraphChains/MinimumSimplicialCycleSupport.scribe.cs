using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.GraphChains;

internal sealed class MinimumSimplicialCycleSupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/GraphChains/MinimumSimplicialCycleSupport";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimum support of a finite simplicial cycle",
        H("Covered facets force a simplex boundary at equality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("covered-facet-support-bound"),
                DeclarationHandle.Create(Module + ".card_ge_rank_add_one"),
                H("Support cardinality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every one-vertex deletion from a member must occur in another member. "
                    + "Choosing such a member for each deletion gives distinct neighbors of the base."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("covered-facet-minimum-support"),
                DeclarationHandle.Create(Module + ".eq_powersetCard_of_card_eq_rank_add_one"),
                H("The equality case"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At equality the base and its neighbors exhaust the support. "
                    + "Covering facets of the neighbors forces their outside vertices to agree. "
                    + "This is the tetrahedral link argument used in the weight-33 nine-cube reduction "
                    + "recorded in Requests #1924."))),
                DescribeRole.Theorem)),
        []));
}
