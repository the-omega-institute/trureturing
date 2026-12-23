using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MarkedConnected;

internal sealed class STNumberingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MarkedConnected/STNumbering.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/eventarjan1976stnumbering");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite simple graph with connected vertex deletions admits an st-order along a chosen edge.",
        H("Ear insertion and st-orders"),
        Blocks(
            Describe.Lean(DescribeId.Create("st-order"), DeclarationHandle.Create(Prefix + "STOrderOn"),
                H("An st-order on a vertex set"), StatementSource.FromAuthor(OrderDefinition()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a simple graph G on V, vertices s and t, a subset A of V, and a natural rank function r on V, the structure requires injectivity of r on A, membership of s and t in A, adjacency of s to t, an earlier adjacent vertex in A for each vertex of A other than s, and a later adjacent vertex in A for each vertex of A other than t."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("existence"), DeclarationHandle.Create(Prefix + "exists_stOrder"),
                H("Existence of an st-order"), StatementSource.FromAuthor(Existence()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For any finite vertex type V, simple graph G, and adjacent vertices s and t, suppose that for every vertex z the induced graph on the complement of z is preconnected. Then there exists a natural rank function whose st-order is valid on the full vertex set. Start with the edge st. Each component of the unnumbered complement has two distinct attachments to the numbered set, by preconnectivity after deletion of one attachment. Choose a simple path between the attachments through the unnumbered component. Insert its vertices in path order between the two existing ranks. The earlier and later neighbor properties are preserved and the unnumbered set strictly decreases."))),
                DescribeRole.Theorem))));

    private static Formula OrderDefinition()
    {
        var vertices = F.Id("V");
        var set = F.Id("A");
        var graph = F.Id("G");
        var source = F.Id("s");
        var sink = F.Id("t");
        var rank = F.Id("r");
        var x = F.Id("x");
        var y = F.Id("y");
        var earlier = All("x", set, If(Rel(x, FormulaRelationOperator.NotEqual, source),
            Some("y", set, And(Rel(new Formula.Apply(F.Id("r"), [y]), FormulaRelationOperator.LessThan, new Formula.Apply(F.Id("r"), [x])),
                Call("Adj", graph, y, x)))));
        var later = All("x", set, If(Rel(x, FormulaRelationOperator.NotEqual, sink),
            Some("y", set, And(Rel(new Formula.Apply(F.Id("r"), [x]), FormulaRelationOperator.LessThan, new Formula.Apply(F.Id("r"), [y])),
                Call("Adj", graph, x, y)))));
        var conditions = And(Call("InjOn", rank, set),
            And(Rel(source, FormulaRelationOperator.MemberOf, set),
                And(Rel(sink, FormulaRelationOperator.MemberOf, set),
                    And(Call("Adj", graph, source, sink), And(earlier, later)))));
        var definition = new Formula.Logic(Call("STOrderOn", graph, source, sink, set, rank),
            FormulaLogicOperator.Iff, conditions);
        return Disp(All("V", F.Id("Type"), All("G", Call("SimpleGraph", vertices),
            All("s", vertices, All("t", vertices, All("A", Call("Set", vertices),
                All("r", RankType(vertices), definition)))))));
    }

    private static Formula Existence()
    {
        var vertices = F.Id("V");
        var graph = F.Id("G");
        var source = F.Id("s");
        var sink = F.Id("t");
        var deletion = Seq(vertices, Sp, Setminus, Sp, new Formula.SetLiteral([F.Id("z")]));
        var premises = And(Call("Finite", vertices), And(Call("Adj", graph, source, sink),
            All("z", vertices, Call("Preconnected", Call("induce", graph, deletion)))));
        var conclusion = Some("r", RankType(vertices),
            Call("STOrderOn", graph, source, sink, vertices, F.Id("r")));
        return Disp(All("V", F.Id("Type"), All("G", Call("SimpleGraph", vertices),
            All("s", vertices, All("t", vertices, If(premises, conclusion))))));
    }

    private static Formula RankType(Formula vertices) =>
        Seq(Open, new Formula.TypeArrow(vertices, Seq(Mathbb, Grp(F.Id("N")))), Close);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);

    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);

    private static Formula And(Formula first, Formula second) =>
        new Formula.Logic(first, FormulaLogicOperator.And, second);

    private static Formula If(Formula premises, Formula body) =>
        new Formula.Logic(premises, FormulaLogicOperator.Implies, body);
}
