using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class KnorOrderTenDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/KnorOrderTen.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The graph with graph6 code IsPH@CYDO represents precisely the simple cubic graphs of order ten with ordinary strong index six.",
        H("The ordinary strong index at order ten"),
        Blocks(
            Describe.Lean(DescribeId.Create("order-ten-index-six"),
                DeclarationHandle.Create(Prefix + "orderTen_strongIndex_eq_six_iff"),
                H("The isomorphism classification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a simple cubic graph on ten vertices the conflict graph has chromatic number six if and only if the graph is isomorphic to the representative with graph6 code IsPH@CYDO. Each of the 45 planted presentations has an explicit relabeling to a representative. Every representative with index seven has at most two independent triples in its conflict graph. A strong six-coloring would require at least three, since each class has size at most three and there are fifteen edges. The representatives of indices five and six have matching clique lower bounds and proper colorings."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("survivor-connected-cubic"),
                DeclarationHandle.Create(Prefix + "survivor_connected_cubic"),
                H("Connectedness and regularity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The representative IsPH@CYDO is connected and cubic."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("order-ten-exclusion-reduction"),
                DeclarationHandle.Create(Prefix + "orderTen_exclusion_iff_survivor_listColorable"),
                H("Reduction of the list-coloring question"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("There is no connected simple cubic graph on ten vertices with ordinary strong index six and list strong index greater than six if and only if the fifteen-vertex conflict graph of IsPH@CYDO is six-choosable. This is the order-ten case of the minimum-order question on pages 2 and 13 of Knor and Škrekovski, arXiv:2612.27530v1. <https://arxiv.org/abs/2612.27530v1>"))),
                DescribeRole.Theorem))));
}
