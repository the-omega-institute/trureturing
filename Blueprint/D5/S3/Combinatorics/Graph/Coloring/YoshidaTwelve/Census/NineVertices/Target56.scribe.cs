using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices;

internal sealed class YoshidaTwelveTarget56Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-edge census graph ``H`??OGB`` has ordinary and target Ramsey numbers twelve.",
        H("Ramsey numbers of the graph ``H`??OGB``"),
        Blocks(Describe.Lean(
            DescribeId.Create("target56-exact"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56.exact"),
            H("Exact forcing orders for ``H`??OGB``"),
            StatementSource.FromAuthor(Disp(ExactForcingOrders())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "The graph G is the canonical graph6 decoding of ``H`??OGB``. Its ordinary and target " +
                    "Ramsey numbers are the least positive host orders that force a monochromatic copy and " +
                    "a target chain, respectively. A checked vertex permutation identifies the certificate " +
                    "graph ``H?`@?b?`` with G.")),
                Paragraph(Text(
                    "The upper bound starts with the 6,178 catalog representatives on eight vertices " +
                    "up to vertex relabeling and color exchange. The checked prefix trees cover all four " +
                    "successive incident masks, whose widths are eight, nine, ten and eleven. " +
                    "Each accepted chain has nested abstract edge sets of sizes " +
                    "one through six, injective placements, one color per link and pairwise disjoint " +
                    "occupied host edges. The last link is a monochromatic copy of G. Restricting a larger host coloring to twelve " +
                    "vertices gives a chain that embeds into the larger host.")),
                Paragraph(Text(
                    "The shared lower-bound argument uses the eleven-vertex coloring with red graph J~~~~{????? and " +
                    "its red clique of size eight and blue vertex cover of size three. Every vertex of G " +
                    "is incident to an edge, so a red copy needs nine clique vertices. Four disjoint edges " +
                    "of G would require four distinct vertices in the blue cover. Restricting the coloring " +
                    "rules out ordinary forcing at every smaller positive order."))),
            DescribeRole.Theorem))));

    private static Formula ExactForcingOrders()
    {
        var graph = FormulaDsl.Id("G");
        var vertices = new Formula.SetLiteral([D(0), D(1), D(2), D(3), D(4), D(5), D(6), D(7), D(8)]);
        var edges = new Formula.SetLiteral([Edge(0, 1), Edge(2, 3), Edge(4, 6),
            Edge(5, 7), Edge(6, 8), Edge(7, 8)]);
        return new Formula.Aligned([
            Seq(FormulaDsl.Text, Grp(FormulaDsl.Id("let")), Quad, Sp, graph, Sp, Colon, Eq, Sp,
                Open, vertices, Comma, Sp, edges, Close, Quad,
                FormulaDsl.Text, Grp(FormulaDsl.Id("in"))),
            new Formula.Logic(LeastForcingOrder("OrdinaryForces", graph),
                FormulaLogicOperator.And, LeastForcingOrder("TargetForces", graph))
        ]);
    }

    private static Formula LeastForcingOrder(string predicate, Formula graph)
    {
        var order = FormulaDsl.Id("n");
        var forces = new Formula.FunctionCall(FormulaIdentifier.Create(predicate), [graph, order]);
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, order);
        var orders = Seq(OpenBrace, order, Sp, InMacro, Sp, Mathbb, Grp(FormulaDsl.Id("N")),
            Sp, Mid, Sp, new Formula.Logic(positive, FormulaLogicOperator.And, forces), CloseBrace);
        return new Formula.FunctionCall(FormulaIdentifier.Create("IsLeast"), [orders, D(1, 2)]);
    }

    private static Formula Edge(byte first, byte second) => new Formula.SetLiteral([D(first), D(second)]);
}
