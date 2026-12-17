using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DegreeSpread;

internal sealed class CaroZarbDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/carozarb2026spreads");
    private static readonly Formula Naturals = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
    private static readonly Formula Reals = F.Seq(F.Mathbb, F.Grp(F.Id("R")));

    public DocumentDefinition Create()
    {
        var v = Id("v");
        var vertices = Id("V");
        var graph = Id("G");
        var n = Id("n");
        var d = Id("d");
        var k = Id("k");
        var a = Id("a");
        var c = Id("c");
        var window = Call("degreeWindow", graph, k, a);
        var spread = Call("degreeSpread", graph, k);
        var md = Call("MD", n, d, k);
        var mt = Call("MT", n, d, k);

        return DocumentDefinition.Create(ScribeDocument.Create(
            GeneralHeader(Owner, "Uniform additive degree spread comparison and common normalized limits.",
                "evidence-not-specified-by-formal-manifest"),
            H("Minimum degree spreads and their common limit"),
            Blocks(
                Node("degree-window", "Inclusive degree windows", "degreeWindow",
                    Equal(window, F.Seq(F.OpenBrace, v, F.Sp, F.InMacro, F.Sp, vertices, F.Sp, F.Mid, F.Sp,
                        new Formula.RelationChain(FormulaRelationOperator.LessThanOrEqual,
                            [a, Call("deg", graph, v), Add(a, k)]), F.CloseBrace)),
                    "For a simple graph on a finite vertex type V, a and k are natural numbers. A window counts "
                    + "vertices with degrees between a and a + k, including both endpoints and all repeated degrees.",
                    DescribeRole.Definition),
                Node("degree-spread", "Maximum window count", "degreeSpread",
                    Equal(spread, F.Seq(new Formula.Subscript(F.Max,
                            new Formula.RelationChain(FormulaRelationOperator.LessThanOrEqual,
                                [Num(0), a, new Formula.Absolute(vertices)])), F.Sp, new Formula.Absolute(window))),
                    "The maximum ranges over integer starts. All degrees are strictly below the vertex count, "
                    + "so larger starts have empty windows. A nonempty set of vertices with degree range at "
                    + "most k fits in the window that starts at its minimum degree. For k = 0 the spread is "
                    + "the largest multiplicity of a single degree.",
                    DescribeRole.Definition),
                Node("md", "Minimum over edge-maximal d-degenerate graphs", "MD",
                    Equal(md, SpreadInfimum("IsMaximalDegenerate", graph, n, d, spread)),
                    "CaroZarb.MD is the natural infimum of the attainable spreads. When d is at most n, "
                    + "the class is nonempty and the infimum is attained.",
                    DescribeRole.Definition),
                Node("mt", "Minimum over d-trees", "MT",
                    Equal(mt, SpreadInfimum("IsDTree", graph, n, d, spread)),
                    "CaroZarb.MT is the natural infimum of the attainable spreads. When d is at most n, "
                    + "a schedule that retires each arrival at its own step supplies a d-tree, and the infimum is attained.",
                    DescribeRole.Definition),
                Node("lower-comparison", "Comparison by graph-class inclusion", "md_le_mt",
                    ForParameters(Implies(Le(d, n), Le(md, mt)), "n", "d", "k"),
                    "Every d-tree is edge-maximal d-degenerate. Apply that inclusion to a d-tree attaining MT. "
                    + "This is the lower comparison used in the limit proof.",
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("uniform-additive-bound"), Handle("mt_le_md_add"),
                    H("Uniform additive upper bound"),
                    StatementSource.FromAuthor(F.Disp(ForParameters(
                        Le(mt, Add(md,
                            F.Seq(F.Open, Subtract(Multiply(Num(2), d), Num(1)), F.Close))),
                        "n", "d", "k"))),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("For 0 < d < n, start with a maximal d-degenerate minimizer in a saturated order with "
                            + "d initial vertices and L = n − d arrivals. Use the arrival degree excesses above d as "
                            + "durations. Add the shortfall up to dL to the last original arrival, whose degree is d. "
                            + "The adjustment is positive because total degree excess is d(L − 1).")),
                        Paragraph(Text("The cyclic ordering keeps the adjusted label last. Each unwrapped arrival "
                            + "matches its original degree, and the wrapped final arrival still has degree d. "
                            + "Only the d seeds and at most d − 1 other wrapped arrivals are unmatched. The same "
                            + "degree-preserving pairing works for every width and every window start.")),
                        Paragraph(Text("For n < d the d-tree class is empty and its natural infimum is zero, "
                            + "so the upper bound follows from nonnegativity. "
                            + "At n = d the complete graph is the unique edge-maximal d-degenerate graph "
                            + "and is a d-tree. At d = 0 the edgeless graph is the unique member of both classes "
                            + "and both optima equal n. The subtraction in the bound is natural subtraction, "
                            + "so the additive term is zero at d = 0.")),
                        Paragraph(Text("The conjecture immediately after Problem 35 asks for an absolute multiple "
                            + "of d bounding the gap for every positive d and natural k at all sufficiently large "
                            + "orders. The comparison gives constant 2 at every order n greater than d."))),
                    DescribeRole.Theorem,
                    openProblemResolutionClaim: new OpenProblemResolutionClaim(
                        ProblemSlugRef.Create("caro-zarb-2026-uniform-additive-conjecture"),
                        ResolutionKind.Proved)),
                Describe.Lean(DescribeId.Create("common-normalized-limit"), Handle("exists_normalized_limits"),
                    H("Both normalized optima converge to a common real limit"),
                    StatementSource.FromAuthor(F.Disp(ForParameters(
                        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("c"), Reals,
                            And(Equal(NormalizedLimit(mt, n), c), Equal(NormalizedLimit(md, n), c))), "d", "k"))),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("For positive d, glue two minimizing d-trees along their initial d-clique and concatenate "
                            + "the attachment orders. Degrees off the shared clique are preserved. For each window, "
                            + "the shared clique contributes at most d vertices above the sum of the original counts.")),
                        Paragraph(Text("With d and k fixed, add d to MT at order d + L for positive L and use zero "
                            + "at L = 0. The resulting nonnegative sequence is subadditive, so Fekete's lemma "
                            + "gives convergence after division by L. The factors L/(d + L) and d/(d + L) "
                            + "give the full-order normalization.")),
                        Paragraph(Text("The separate theorems "),
                            Ref(Owner + ".md_le_mt"),
                            Text(" and "),
                            Ref(Owner + ".mt_le_md_add"),
                            Text(" give the squeeze at every shifted order d + L, including L = 0. "
                                + "Here n tends to infinity through the natural numbers and each quotient is real.")),
                        Paragraph(Text("At d = 0 both optima equal n, so both quotients are 1 for n > 0. "
                            + "The common-limit theorem answers Problem 35 for every pair of parameters in its "
                            + "published range, with d positive and k natural."))),
                    DescribeRole.Theorem,
                    openProblemResolutionClaim: new OpenProblemResolutionClaim(
                        ProblemSlugRef.Create("caro-zarb-2026-problem-35"),
                        ResolutionKind.Proved)))));
    }

    private static DocumentBlock Node(string id, string title, string name, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), Handle(name), H(title), StatementSource.FromAuthor(F.Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);

    private static DeclarationHandle Handle(string name) => DeclarationHandle.Create(Owner + "." + name);

    private static Formula SpreadInfimum(string graphClass, Formula graph, Formula order, Formula d, Formula spread) =>
        F.Seq(F.Operatorname, F.Grp(F.Id("inf")), F.Sp,
            F.OpenBrace, spread, F.Sp, F.Mid, F.Sp,
            graph, F.Sp, F.InMacro, F.Sp, Call("SimpleGraph", Call("Fin", order)), F.Comma, F.Sp,
            Call(graphClass, graph, d), F.CloseBrace);

    private static Formula NormalizedLimit(Formula value, Formula index) =>
        F.Seq(new Formula.Subscript(F.Lim, F.Seq(index, F.To, F.Infty)), F.Sp, new Formula.Fraction(value, index));

    private static Formula ForParameters(Formula body, params string[] variables) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. variables.Select(variable => new Formula.BoundVariable(FormulaIdentifier.Create(variable), Naturals))], body);

    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
