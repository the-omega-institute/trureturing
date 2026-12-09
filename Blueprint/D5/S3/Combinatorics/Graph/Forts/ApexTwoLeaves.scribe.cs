using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class ApexTwoLeavesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.";

    public DocumentDefinition Create()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var x = F.Id("x");
        var y = F.Id("y");
        var b = F.Id("b");
        var f = F.Id("F");
        var t = F.Id("T");
        var vertices = Call("Vertex", v);
        var sets = Call("Finset", v);
        var extendedSets = Call("Finset", vertices);
        var ext = Call("graph", g);
        var pair = Call("leafPair", v);
        var embedded = Call("map", Call("old", v), t);
        var noIsolates = All("x", v, Exists("y", v, Call("Adj", g, x, y)));
        Formula Increment(string invariant) => Graph(v, Finite(v, g, Imp(noIsolates,
            Eq(Call(invariant, ext), Add(Call(invariant, g), D(1))))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "An apex and two leaves increase fort packing and both forcing numbers by one when the old graph has no isolated vertices.",
            H("Connecting a graph with an apex and two leaves"),
            Blocks(
                Node("old-vertex-type", "Vertex", "Vertices of the extension",
                    All("V", F.Id("Type"), Eq(vertices, Call("Option", Call("Sum", v, F.Id("Bool"))))),
                    "The option's none value is the apex. A present value is either an old vertex or one of two Boolean labels for the new leaves.", DescribeRole.Definition),
                Node("old-vertex-embedding", "old", "Embedding of old vertices",
                    All("V", F.Id("Type"), All("x", v, Eq(Call("old", x), Call("some", Call("inl", x))))),
                    "The embedding preserves the old vertex label.", DescribeRole.Definition),
                Node("new-leaf", "leaf", "Leaf labels",
                    All("V", F.Id("Type"), All("b", F.Id("Bool"), Eq(Call("leaf", v, b), Call("some", Call("inr", b))))),
                    "Each Boolean selects one new leaf.", DescribeRole.Definition),
                Node("new-leaf-pair", "leafPair", "The two leaves",
                    All("V", F.Id("Type"), WithInstance(Call("DecidableEq", v), Eq(pair,
                    Seq(OpenBrace, Call("leaf", v, F.Id("false")), Comma, Sp, Call("leaf", v, F.Id("true")), CloseBrace)))),
                    "The pair consists of the leaves labeled false and true.", DescribeRole.Definition),
                Node("apex-extension", "graph", "The extended graph",
                    Graph(v, Eq(ext, Call("comap", Call("universalJoin", Call("disjointSum", g, Call("emptyGraph", F.Id("Bool")))), Call("optionEquivSumPUnit", vertices)))),
                    "Take the disjoint sum of the old graph and two isolated vertices and join it to a one-vertex graph. Transport adjacency to the option type. All old edges are preserved and the two leaf edges meet only at the new apex.", DescribeRole.Definition),
                Node("apex-adjacency-decision", "instDecidableRelVertexAdjGraph", "Decidable adjacency",
                    Graph(v, WithInstance(Call("DecidableRel", Call("Adj", g)), Call("DecidableRel", Call("Adj", ext)))),
                    "Case analysis on the option and sum constructors decides adjacency from the old adjacency decision and the new edges.", DescribeRole.Definition),
                Node("leaf-pair-fort", "leafPair_isFort", "The leaf pair is a fort",
                    Graph(v, Finite(v, g, Call("IsFort", ext, pair))),
                    "The apex sees two selected neighbors and every other outside vertex sees zero.", DescribeRole.Theorem),
                Node("old-fort-has-second", "not_isFort_singleton", "Every old fort vertex has a second vertex",
                    Graph(v, Finite(v, g, Imp(noIsolates, All("T", sets, Imp(Call("IsFort", g, t),
                    All("x", v, Imp(Mem(x, t), Exists("y", v, And(Mem(y, t), Ne(y, x)))))))))),
                    "If the fort were a singleton, a neighbor of its sole member would see exactly one fort vertex. The no-isolates hypothesis gives that neighbor.", DescribeRole.Theorem),
                Node("old-fort-embedding", "map_old_isFort", "Old forts remain forts",
                    Graph(v, Finite(v, g, Imp(noIsolates, All("T", sets, Imp(Call("IsFort", g, t), Call("IsFort", ext, embedded)))))),
                    "An old fort has at least two vertices, so its image passes the apex condition. Old outside vertices preserve their selected neighbors, and the new leaves have none.", DescribeRole.Theorem),
                Node("extended-fort-contains", "fort_contains_leafPair_or_old", "Every extended fort contains one of the two kinds",
                    Graph(v, Finite(v, g, All("F", extendedSets, Imp(Call("IsFort", ext, f),
                    Or(Sub(pair, f), Exists("T", sets, And(Call("IsFort", g, t), Sub(embedded, f)))))))),
                    "A fort containing the apex contains both leaves. If it omits the apex, any nonempty restriction to old vertices is an old fort. A fort made from leaves alone must contain both. This direction applies to every old graph.", DescribeRole.Theorem),
                Node("apex-packing-increment", "fortPackingNumber_graph", "Fort packing increases by one",
                    Increment("ft"),
                    "A maximum old packing and the leaf pair form an extended packing. Conversely, at most one packed fort contains both leaves, and the rest can be restricted to disjoint old forts.", DescribeRole.Theorem),
                Node("apex-zero-forcing-increment", "zeroForcingNumber_graph", "Ordinary zero forcing increases by one",
                    Increment("Z"),
                    "A transversal restricts to an old transversal and must meet the leaf pair. Extending an old transversal by one leaf meets all extended forts.", DescribeRole.Theorem),
                Node("apex-fractional-increment", "fractionalZeroForcingNumber_graph", "Fractional zero forcing increases by one",
                    Increment("Zstar"),
                    "Restrict a cover to old vertices and use the leaf-pair constraint to charge at least one extra unit. Take an optimal old cover from fractionalZeroForcing_attained and extend it by placing weight one on a leaf and zero on the apex and other leaf.", DescribeRole.Theorem)),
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
    private static Formula Ne(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Mem(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.MemberOf, right);
    private static Formula Sub(Formula left, Formula right) => Seq(left, Sp, Subseteq, Sp, right);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula Imp(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula WithInstance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Graph(Formula v, Formula body) => All("V", F.Id("Type"), All("G", Call("SimpleGraph", v), body));
    private static Formula Finite(Formula v, Formula g, Formula body) =>
        WithInstance(Call("Fintype", v), WithInstance(Call("DecidableEq", v),
            WithInstance(Call("DecidableRel", Call("Adj", g)), body)));
}
