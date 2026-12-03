using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.UnicyclicMinimization;

internal sealed class GlobalMinimumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/UnicyclicMinimization/GlobalMinimum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/alghafridossouolory2026connectedsets");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact finite search gives the smallest connected induced set count and all minimizing unicyclic graphs at fixed order and cut count.",
        H("Connected induced sets in unicyclic graphs"),
        Blocks(
            Entry("global-unicyclic-minimum", "result", "Exact minimum and all equality cases",
                StatementSource.FromAuthor(Disp(ResultFormula())), DescribeRole.Theorem,
                "The class requires connectedness, equal edge and vertex counts, order n and exactly c vertices whose deletion disconnects the graph. It is nonempty exactly when n is at least c + 3. A graph attains the computed count in each feasible class. The objective counts nonempty vertex subsets inducing a connected graph. Strict bridge reattachments force every minimizing rooted attachment to have its cut vertices on a path. Strict concavity in two positive path lengths then leaves at most one off-cycle cut path. Enumerating its feasible cycle and leaf data gives the least score and every tying code. The equality predicate represents the cycle for c = 0 and every graph isomorphic to a tying code for positive c. Several codes can represent the same graph. For c = 0 the count is n(n − 1) + 1. The result covers the middle interval in §8.4(4). In the other listed range, c = n − 3, Dossou-Olory’s Theorem 9 already gives the triangle tadpole and its exact count.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alghafri-dossou-olory-2026-unicyclic-cut-minima"),
                    ResolutionKind.Proved, [DeclarationHandle.Create(Owner + "global_attainment")])),
            Entry("global-unicyclic-attainment", "global_attainment", "Attainment in every feasible class",
                StatementSource.FromAuthor(Disp(AttainmentFormula())), DescribeRole.Theorem,
                "For each feasible order and cut count, the finite search produces a graph attaining the minimum. With zero cuts, the cycle realizes it. With positive cuts, a least-score feasible pattern realizes it."),
            Entry("five-noncut-minimum", "global_five_noncut", "Closed formula with five non-cut vertices",
                StatementSource.FromAuthor(Disp(FiveFormula())), DescribeRole.Theorem,
                "For c at least five and n = c + 5, the minimum is the binomial coefficient c choose 2 plus 10c + 26. The only minimizing isomorphism class is the square with a path of c − 1 edges from one cycle vertex to a vertex bearing two leaves."))));

    private static DocumentBlock Entry(string id, string name, string heading,
        StatementSource statement, DescribeRole role, string prose,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
            statement, AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))),
            role, resolution);

    private static Formula Par(Formula body) => Seq(Open, body, Close);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(variable, Sp, Colon, Sp, type)), Comma, Sp, body);

    private static Formula ForGraphs(Formula v, Formula g, Formula body) =>
        All(v, F.Id("Type"), Seq(OpenBracket, Call("Finite", v), CloseBracket, Comma, Sp,
            All(g, Call("SimpleGraph", v), body)));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula AttainmentFormula()
    {
        var n = F.Id("n");
        var c = F.Id("c");
        var v = F.Id("V");
        var g = F.Id("G");
        var score = Call("familyMinimumScore", c, Par(Seq(n, Minus, c)));
        var graph = Seq(Exists, Sp, Par(Seq(g, Sp, Colon, Sp, Call("SimpleGraph", v))),
            Comma, Sp, Par(Seq(Call("InClass", g, n, c), Sp, Land, Sp,
                Call("connectedSetCount", g), Eq, score)));
        var witness = Seq(Exists, Sp, Par(Seq(v, Sp, Colon, Sp, F.Id("Type"))),
            Comma, Sp, Exists, Sp, Par(Seq(F.Id("h"), Sp, Colon, Sp, Call("Finite", v))),
            Comma, Sp, graph);
        return All(n, Naturals, All(c, Naturals, Seq(c, Plus, D(3), Leq, Sp, n,
            Implies, Sp, witness)));
    }

    private static Formula FiveFormula()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var c = F.Id("c");
        var n = Par(Seq(D(5), Plus, c));
        var closed = Seq(Call("binomial", c, D(2)), Plus, D(1, 0), Cdot, Sp, c, Plus, D(2, 6));
        var score = Call("familyMinimumScore", c, Par(Seq(n, Minus, c)));
        var square = Call("squarePatternGraph", c);
        var iso = Call("Nonempty", Call("GraphIso", g, square));
        var equality = Par(Seq(Call("EqualityCase", g, n, c), Iff, Sp, iso));
        var conclusion = Par(Seq(score, Eq, closed, Sp, Land, Sp, equality));
        return ForGraphs(v, g, All(c, Naturals, Seq(Call("InClass", g, n, c), Implies, Sp,
            D(5), Leq, Sp, c, Implies, Sp, conclusion)));
    }

    private static Formula ResultFormula()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var n = F.Id("n");
        var c = F.Id("c");
        var minimum = Call("familyMinimumScore", c, Par(Seq(n, Minus, c)));
        var count = Call("connectedSetCount", g);
        var conclusion = Seq(
            new Formula.Relation(minimum, FormulaRelationOperator.LessThanOrEqual, count),
            Sp, Land, Sp, Par(Seq(count, Eq, minimum, Iff, Sp, Call("EqualityCase", g, n, c))));
        return ForGraphs(v, g, All(n, Naturals, All(c, Naturals,
            Seq(Call("InClass", g, n, c), Implies, Sp, Par(conclusion)))));
    }
}
