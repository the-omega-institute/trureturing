using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MarkedConnected;

internal sealed class Conjecture51Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/alghafridossouolory2026connectedsets");
    private static readonly LibraryNoteRef Numbering =
        LibraryNoteRef.Create("D5/L/Combinatorics/eventarjan1976stnumbering");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected induced sets containing every mark satisfy the triangular gap lower bound.",
        H("Alghafri–Dossou-Olory Conjecture 51"),
        Blocks(
            Node("marked-count", "Count of connected marked supersets", "markedCount", CountDefinition(),
                "On a finite vertex type, count the finite vertex subsets A for which S is a subset of A and the simple graph induced by G on A is connected. Connectivity includes nonemptiness.", DescribeRole.Definition),
            Node("gap-minimum", "Minimum triangular cost", "gapMinimum", GapDefinition(),
                "For natural numbers ell and m, take the infimum in the naturals of the costs of all functions g from Fin ell to the naturals whose sum equals m. The cost is the sum of binomial coefficients choose(g(i)+1,2). For positive ell this is the minimum over a nonempty set of costs and agrees with the triangular gap cost in Section 8.3.", DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("order-bound"), DeclarationHandle.Create(Prefix + "markedCount_of_stOrder"),
                H("The marked-set bound from an st-order"), StatementSource.FromAuthor(OrderBound()),
                AssessedProvenance.FromRepo(Source, Numbering),
                Blocks(Paragraph(Text("Let V be finite and G a simple graph. Let s,t and r form an st-order on the full vertex set. For every finite set S containing s, the marked count is at least one plus gapMinimum applied to the cardinality of S and the number of unmarked vertices. Assign each unmarked vertex to its most recent marked predecessor. The gap sizes sum to the number of unmarked vertices. For each unordered pair of vertices in a gap, allowing equal endpoints, delete the closed rank interval between them. The prefix stays connected to s and any surviving suffix stays connected to t. The edge st joins the two surviving pieces. No mark is deleted. Distinct endpoint pairs give distinct complements, and the spanning order also connects the full vertex set, supplying one additional connected set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("conjecture"), DeclarationHandle.Create(Prefix + "conjecture51"),
                H("Conjecture 51"), StatementSource.FromAuthor(Conjecture()),
                AssessedProvenance.FromRepo(Source, Numbering),
                Blocks(Paragraph(Text("For every finite simple graph G with at least three vertices, assume G is connected and every graph obtained by deleting one vertex is connected. For every nonempty finite marked subset S, markedCount G S is at least 1 + gapMinimum(|S|, |V| - |S|). Choose a marked vertex s and a neighbor t, use the st-order existence theorem for that edge, and apply the marked-set bound. This gives the asserted inequality for every 2-connected graph in the stated class."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alghafri-dossou-olory-2026-conjecture-51"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string id, string title, string name, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula CountDefinition()
    {
        var subsets = Seq(OpenBrace, F.Id("A"), Colon, Sp, Call("Finset", F.Id("V")), Sp, Mid, Sp,
            And(Rel(F.Id("S"), FormulaRelationOperator.SubsetOf, F.Id("A")),
                Call("Connected", Call("induce", F.Id("G"), Call("toSet", F.Id("A"))))),
            CloseBrace);
        return Disp(GraphAndMarks(If(Call("Fintype", F.Id("V")),
            Rel(Call("markedCount", F.Id("G"), F.Id("S")), FormulaRelationOperator.Equal,
                Call("card", subsets)))));
    }

    private static Formula GapDefinition()
    {
        var indices = Call("Fin", Ell);
        var size = Rel(SumOver(indices, new Formula.Apply(F.Id("g"), [F.Id("i")])), FormulaRelationOperator.Equal, F.Id("m"));
        var pairs = Call("choose", new Formula.Binary(new Formula.Apply(F.Id("g"), [F.Id("i")]), FormulaBinaryOperator.Add, D(1)), D(2));
        var cost = Rel(SumOver(indices, pairs), FormulaRelationOperator.Equal, F.Id("c"));
        var costs = Seq(OpenBrace, F.Id("c"), Colon, Sp, Naturals, Sp, Mid, Sp,
            Some("g", Seq(Open, new Formula.TypeArrow(indices, Naturals), Close), And(size, cost)), CloseBrace);
        var definition = Rel(Call("gapMinimum", Ell, F.Id("m")), FormulaRelationOperator.Equal, Call("sInf", costs));
        return Disp(Seq(Forall, Sp, Ell, Comma, F.Id("m"), Colon, Sp, Naturals, Comma, Sp, definition));
    }

    private static Formula OrderBound()
    {
        var vertices = F.Id("V");
        var premises = And(Call("Fintype", vertices),
            And(Call("STOrderOn", F.Id("G"), F.Id("s"), F.Id("t"), vertices, F.Id("r")),
                Rel(F.Id("s"), FormulaRelationOperator.MemberOf, F.Id("S"))));
        return Disp(GraphAndMarks(All("s", vertices, All("t", vertices,
            All("r", Seq(Open, new Formula.TypeArrow(vertices, Naturals), Close), If(premises, Bound()))))));
    }

    private static Formula Conjecture()
    {
        var vertices = F.Id("V");
        var graph = F.Id("G");
        var deletion = Seq(vertices, Sp, Setminus, Sp, new Formula.SetLiteral([F.Id("z")]));
        var premises = And(Call("Fintype", vertices),
            And(Rel(D(3), FormulaRelationOperator.LessThanOrEqual, Call("card", vertices)),
                And(Call("Connected", graph),
                    And(All("z", vertices, Call("Connected", Call("induce", graph, deletion))),
                        Call("Nonempty", F.Id("S"))))));
        return Disp(GraphAndMarks(If(premises, Bound())));
    }

    private static Formula Bound()
    {
        var marks = Call("card", F.Id("S"));
        var unmarked = new Formula.Binary(Call("card", F.Id("V")), FormulaBinaryOperator.Subtract, marks);
        var lower = new Formula.Binary(D(1), FormulaBinaryOperator.Add, Call("gapMinimum", marks, unmarked));
        return Rel(lower, FormulaRelationOperator.LessThanOrEqual, Call("markedCount", F.Id("G"), F.Id("S")));
    }

    private static Formula GraphAndMarks(Formula body) =>
        All("V", F.Id("Type"), All("G", Call("SimpleGraph", F.Id("V")), All("S", Call("Finset", F.Id("V")), body)));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula SumOver(Formula domain, Formula term) =>
        Seq(Sum, Underscore, Grp(F.Id("i"), Sp, InMacro, Sp, domain), Sp, term);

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
