using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CycleSystems;

internal sealed class CorryCycleSystemsGraphicCycleSystemDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/corry2025cycle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Graphic circuits are edge sets of closed walks satisfying Mathlib's IsCycle predicate.",
        H("Cycle systems on finite simple graphs"),
        Blocks(
            Describe.Lean(DescribeId.Create("corry-circuit"), DeclarationHandle.Create(Prefix + "Circuit"),
                H("Graphic circuits"), StatementSource.FromAuthor(Disp(Circuit())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Each edge is an unordered pair of vertices. A circuit is the set of edges of a simple closed cycle in the graph."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-union-of-circuits"), DeclarationHandle.Create(Prefix + "IsUnionOfCircuits"),
                H("Unions of circuits"), StatementSource.FromAuthor(Disp(IsUnionOfCircuits())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Every edge of the set belongs to a circuit contained in that set."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-unique-union"), DeclarationHandle.Create(Prefix + "UniqueUnion"),
                H("Unique union"), StatementSource.FromAuthor(Disp(UniqueUnion())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("An edge belongs to the unique union of a finite family exactly when it belongs to exactly one member."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-corank"), DeclarationHandle.Create(Prefix + "corank"),
                H("Graphic corank"), StatementSource.FromAuthor(Disp(Corank())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The graph corank uses the natural cardinalities of its edge set, connected components and vertex type. The subtraction is natural-number subtraction."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-cycle-system"), DeclarationHandle.Create(Prefix + "IsCycleSystem"),
                H("Cycle systems"), StatementSource.FromAuthor(Disp(IsCycleSystem())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The family is an unordered finite set of edge sets. Each member is a union of circuits, and the family has size equal to the corank. For every nonempty subfamily its unique union contains a circuit. These are Definitions 3.1 and 3.3 applied to the graphic matroid."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-cycle-systems-type"), DeclarationHandle.Create(Prefix + "CycleSystems"),
                H("Type of cycle systems"), StatementSource.FromAuthor(Disp(CycleSystems())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The subtype retains each finite family of edge sets that satisfies the cycle-system predicate."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-count"), DeclarationHandle.Create(Prefix + "cycleSystemCount"),
                H("Number of cycle systems"), StatementSource.FromAuthor(Disp(CycleSystemCount())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Count the families on the fixed vertex set. The same family with its members listed in a different order counts once. Distinct edge-set families related by a graph automorphism remain distinct."))), DescribeRole.Definition)),
        []));

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Member(Formula owner, string name) => Seq(owner, Dot, Name(name));
    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Paren(Formula formula) => Seq(Open, formula, Close);
    private static Formula Typed(Formula value, Formula type) => Seq(value, Colon, Sp, type);
    private static Formula Binder(Formula value, Formula type) => Paren(Typed(value, type));
    private static Formula Instance(Formula type) => Seq(OpenBracket, type, CloseBracket);
    private static Formula ForAll(Formula value, Formula type, Formula body) =>
        Seq(Forall, Sp, Binder(value, type), Comma, Sp, body);
    private static Formula NatCard(Formula value) => Apply(Member(Name("Nat"), "card"), value);
    private static Formula EdgeType(Formula vertex) => Call("Sym2", vertex);
    private static Formula EdgeSet(Formula vertex) => Call("Finset", EdgeType(vertex));
    private static Formula EdgeFamily(Formula vertex) => Call("Finset", EdgeSet(vertex));

    private static Formula ForGraph(Formula vertex, Formula graph, Formula body, bool decidableEquality = true)
    {
        var vertexBinder = Binder(vertex, Name("Type"));
        var parameters = decidableEquality
            ? Seq(vertexBinder, Sp, Instance(Call("DecidableEq", vertex)))
            : vertexBinder;
        return Seq(Forall, Sp, parameters, Sp, Binder(graph, Call("SimpleGraph", vertex)), Comma, Sp, body);
    }

    private static Formula Circuit()
    {
        var vertex = F.Id("V");
        var graph = F.Id("G");
        var circuit = F.Id("C");
        var start = F.Id("v");
        var walk = F.Id("p");
        return ForGraph(vertex, graph, ForAll(circuit, EdgeSet(vertex),
            Seq(Call("Circuit", graph, circuit), Sp, Iff, Sp,
                Exists, Sp, Binder(start, vertex), Sp,
                Binder(walk, Apply(Member(graph, "Walk"), start, start)), Comma, Sp,
                Member(walk, "IsCycle"), Sp, Land, Sp,
                Equal(Member(Member(walk, "edges"), "toFinset"), circuit))));
    }

    private static Formula IsUnionOfCircuits()
    {
        var vertex = F.Id("V");
        var graph = F.Id("G");
        var edges = F.Id("A");
        var edge = F.Id("e");
        var circuit = F.Id("C");
        return ForGraph(vertex, graph, ForAll(edges, EdgeSet(vertex),
            Seq(Call("IsUnionOfCircuits", graph, edges), Sp, Iff, Sp,
                ForAll(edge, EdgeType(vertex), Seq(edge, Sp, InMacro, Sp, edges, Sp, To, Sp,
                    Exists, Sp, Binder(circuit, EdgeSet(vertex)), Comma, Sp,
                    circuit, Sp, Subseteq, Sp, edges, Sp, Land, Sp,
                    Call("Circuit", graph, circuit), Sp, Land, Sp, edge, Sp, InMacro, Sp, circuit)))));
    }

    private static Formula UniqueUnion()
    {
        var edgeType = F.Id("E");
        var family = F.Id("F");
        var edge = F.Id("e");
        var member = F.Id("A");
        return ForAll(edgeType, Name("Type"), ForAll(family, Call("Finset", Call("Finset", edgeType)),
            Equal(Call("UniqueUnion", family),
                Seq(OpenBrace, Typed(edge, edgeType), Sp, Mid, Sp,
                    Exists, Bang, Sp, Binder(member, Call("Finset", edgeType)), Comma, Sp,
                    member, Sp, InMacro, Sp, family, Sp, Land, Sp,
                    edge, Sp, InMacro, Sp, member, CloseBrace))));
    }

    private static Formula Corank()
    {
        var vertex = F.Id("V");
        var graph = F.Id("G");
        return ForGraph(vertex, graph, Equal(Call("corank", graph),
            Subtract(Add(NatCard(Member(graph, "edgeSet")), NatCard(Member(graph, "ConnectedComponent"))),
                NatCard(vertex))), decidableEquality: false);
    }

    private static Formula IsCycleSystem()
    {
        var vertex = F.Id("V");
        var graph = F.Id("G");
        var family = F.Id("F");
        var member = F.Id("A");
        var subfamily = F.Id("S");
        var circuit = F.Id("C");
        var size = Equal(Member(family, "card"), Call("corank", graph));
        var members = ForAll(member, EdgeSet(vertex),
            Seq(member, Sp, InMacro, Sp, family, Sp, To, Sp, Call("IsUnionOfCircuits", graph, member)));
        var uniqueUnions = ForAll(subfamily, EdgeFamily(vertex),
            Seq(subfamily, Sp, Subseteq, Sp, family, Sp, To, Sp,
                Member(subfamily, "Nonempty"), Sp, To, Sp,
                Exists, Sp, Binder(circuit, EdgeSet(vertex)), Comma, Sp,
                Call("Circuit", graph, circuit), Sp, Land, Sp,
                Paren(Typed(circuit, Call("Set", EdgeType(vertex)))), Sp,
                Subseteq, Sp, Call("UniqueUnion", subfamily)));
        return ForGraph(vertex, graph, ForAll(family, EdgeFamily(vertex),
            new Formula.Aligned([
                Seq(Call("IsCycleSystem", graph, family), Amp, Iff, Sp, size),
                Seq(Amp, Quad, Land, Sp, Paren(members)),
                Seq(Amp, Quad, Land, Sp, Paren(uniqueUnions)),
            ])));
    }

    private static Formula CycleSystems()
    {
        var vertex = F.Id("V");
        var graph = F.Id("G");
        var family = F.Id("F");
        return ForGraph(vertex, graph, Equal(Call("CycleSystems", graph),
            Seq(OpenBrace, Typed(family, EdgeFamily(vertex)), Sp, Slash, Slash, Sp,
                Call("IsCycleSystem", graph, family), CloseBrace)));
    }

    private static Formula CycleSystemCount()
    {
        var vertex = F.Id("V");
        var graph = F.Id("G");
        return ForGraph(vertex, graph, Equal(Call("cycleSystemCount", graph),
            NatCard(Call("CycleSystems", graph))));
    }
}
