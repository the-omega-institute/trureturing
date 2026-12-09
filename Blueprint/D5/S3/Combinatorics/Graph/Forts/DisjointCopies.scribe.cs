using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class DisjointCopiesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Forts/DisjointCopies.";

    public DocumentDefinition Create()
    {
        var iota = F.Id("I");
        var v = F.Id("V");
        var g = F.Id("G");
        var i = F.Id("i");
        var x = F.Id("x");
        var y = F.Id("y");
        var f = F.Id("F");
        var t = F.Id("T");
        var vertices = Call("Prod", iota, v);
        var sets = Call("Finset", v);
        var copy = Call("graph", iota, g);
        var embedded = Call("map", Call("vertex", i), t);
        Formula Context(Formula body) => All("I", F.Id("Type"), Graph(v, body));
        Formula FiniteCopies(Formula body) => WithInstance(Call("Fintype", iota),
            WithInstance(Call("DecidableEq", iota), Finite(v, g, body)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Forts embed into a chosen copy and every fort in a disjoint union contains one obtained this way.",
            H("Forts in disjoint copies"),
            Blocks(
                Node("copy-graph", "graph", "Disjoint copies",
                    Context(Eq(copy, Call("boxProd", Call("emptyGraph", iota), g))),
                    "The Cartesian product with the edgeless graph on the index type places one copy at each index.", DescribeRole.Definition),
                Node("copy-embedding", "vertex", "Embedding into a copy",
                    All("I", F.Id("Type"), All("V", F.Id("Type"), All("i", iota, All("x", v,
                    Eq(Call("vertex", i, x), Seq(Open, i, Comma, Sp, x, Close)))))),
                    "Attach the fixed index to each old vertex.", DescribeRole.Definition),
                Node("copy-adjacency-decision", "instDecidableRelProdAdjGraphOfDecidableEq", "Decidable adjacency",
                    Context(WithInstance(Call("DecidableEq", iota),
                    WithInstance(Call("DecidableRel", Call("Adj", g)), Call("DecidableRel", Call("Adj", copy))))),
                    "Decide equality of indices and adjacency within the original graph.", DescribeRole.Definition),
                Node("copy-adjacency", "adj_iff", "Adjacency within one copy",
                    Context(All("x", vertices, All("y", vertices, Iff(Call("Adj", copy, x, y),
                    And(Call("Adj", g, Call("snd", x), Call("snd", y)), Eq(Call("fst", x), Call("fst", y))))))),
                    "The graph on indices has no edges. Adjacency requires adjacent second coordinates and equal first coordinates.", DescribeRole.Theorem),
                Node("copy-fort-embedding", "map_isFort", "A fort embeds into one copy",
                    Context(FiniteCopies(All("i", iota, All("T", sets, Imp(Call("IsFort", g, t), Call("IsFort", copy, embedded)))))),
                    "Outside vertices in different copies see zero selected neighbors. Those in the chosen copy have their original selected-neighbor counts.", DescribeRole.Theorem),
                Node("copy-fort-restriction", "fort_contains_copy", "Every fort contains a copy of an old fort",
                    Context(FiniteCopies(All("F", Call("Finset", vertices), Imp(Call("IsFort", copy, f),
                    Exists("i", iota, Exists("T", sets, And(Call("IsFort", g, t), Sub(embedded, f)))))))),
                    "Choose a copy that meets the fort. The nonempty restriction stays a fort because all neighbors of each vertex in that copy lie in the copy.", DescribeRole.Theorem)),
            []));
    }

    private static DocumentBlock Node(string id, string name, string title, Formula statement, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Eq(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Sub(Formula left, Formula right) => Seq(left, Sp, Subseteq, Sp, right);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Iff(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula WithInstance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Graph(Formula v, Formula body) => All("V", F.Id("Type"), All("G", Call("SimpleGraph", v), body));
    private static Formula Finite(Formula v, Formula g, Formula body) =>
        WithInstance(Call("Fintype", v), WithInstance(Call("DecidableEq", v),
            WithInstance(Call("DecidableRel", Call("Adj", g)), body)));
}
