using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Hierarchy;

internal sealed class MoutsinasBalanceRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/DirectedGraphs/moutsinas2021hierarchy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A weakly connected weighted directed graph on three vertices has forward and backward democracy coefficients both equal to one, although the graph is unbalanced.",
        H("Democracy coefficients equal to one on an unbalanced graph"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moutsinas-balance-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Conjecture 3.6, second bullet"), StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The second bullet of Conjecture 3.6 states that for a weakly connected directed graph, both democracy coefficients equal one if and only if the graph is balanced. The Lean statement quantifies over finite square matrices of nonnegative real weights with zero diagonal, where positive entries are the arcs. Weak connectivity is connectivity of the underlying undirected simple graph. For each pair of forward and backward levels g and gamma, Definition 3.1 requires each to minimize its Euclidean residual and have least Euclidean norm among the respective minimizers. Section 3 identifies backward quantities with forward quantities on the transposed graph. The two coefficients use Definition 3.2 on A and its transpose, and balance equates the weighted in-degrees in the two orientations at every vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("moutsinas-balance-result"), DeclarationHandle.Create(Prefix + "result"),
                H("An unbalanced three-vertex counterexample"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take the arc-weight matrix A with rows (0,7,1), (6,0,0), (0,1,0), using vertices 0, 1 and 2. Its weights are nonnegative, its diagonal vanishes, and the arcs from 0 to 1 and 0 to 2 give weak connectivity. Its weighted in-degree vector is (6,8,1) and its weighted out-degree vector is (8,6,1). In particular the graph is unbalanced at vertex 0.")),
                    Paragraph(Text("Set g = (7,7,-14)/6. For B = A, the rows of M = lapT(B) are (6,-6,0), (-7,8,-1), (-1,0,1). For B equal to the transpose of A, the rows of M are (8,-7,-1), (-6,6,0), (0,-1,1). The residual vectors M g - d are respectively (-6,-9/2,-9/2) and (-9/2,-6,-9/2). In both cases M transposed times the residual is zero. Expanding the squares for any real vector x gives the squared residual at g plus the squared Euclidean norm of M(x-g), so g minimizes the residual for both matrices.")),
                    Paragraph(Text("For a residual minimizer x, the squared norm of M(x-g) is zero. The first and third rows in the forward case, or the second and third rows in the transposed case, force the coordinates of x-g to agree. Since the coordinates of g sum to zero, for x = g + c(1,1,1) the squared norm of x is the squared norm of g plus 3c squared. Hence g has least norm among residual minimizers in both orientations and supplies both sets of hierarchical levels.")),
                    Paragraph(Text("Each matrix has total arc weight 15. In A the nonzero weighted differences are -7/2 on 0 to 2 and 7/2 on 2 to 1, so their sum is zero. Transposition reverses their signs and again gives zero. Both democracy coefficients therefore equal 1 - 0/15 = 1. The unequal degrees at vertex 0 contradict the implication from both coefficients being one to balance."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("moutsinas-2021-democracy-balance-equivalence"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);
    private static Formula Equal(Formula left, Formula right) =>
        Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, right);
    private static Formula AllIn(Formula variable, Formula domain, Formula body) =>
        Seq(Forall, Sp, variable, Sp, InMacro, Sp, domain, Comma, Sp, body);
    private static Formula AllOf(Formula variables, Formula body) =>
        Seq(Forall, Sp, variables, Comma, Sp, body);
    private static Formula Entry(Formula i, Formula j) => new Formula.Apply(F.Id("A"), [i, j]);

    private static Formula ClaimFormula()
    {
        Formula n = F.Id("n"), a = F.Id("A"), g = F.Id("g"), gamma = F.Id("gamma");
        Formula i = F.Id("i"), j = F.Id("j");
        Formula reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula vectors = new Formula.Power(reals, n);
        Formula matrices = new Formula.Power(reals, Seq(n, Sp, Times, Sp, n));
        Formula transpose = new Formula.Power(a, F.Id("T"));
        Formula nonneg = AllOf(Seq(i, Comma, Sp, j),
            Rel(D(0), FormulaRelationOperator.LessThanOrEqual, Entry(i, j)));
        Formula diag = AllOf(i, Equal(Entry(i, i), D(0)));
        Formula equalCoefficients = new Formula.Logic(
            Equal(Call("forwardDemocracy", a, g), D(1)), FormulaLogicOperator.And,
            Equal(Call("forwardDemocracy", transpose, gamma), D(1)));
        Formula balance = AllOf(i, Equal(Call("indeg", a, i), Call("indeg", transpose, i)));
        Formula equivalence = new Formula.Logic(Parenthesized(equalCoefficients),
            FormulaLogicOperator.Iff, Parenthesized(balance));
        Formula conclusion = AllIn(g, vectors, AllIn(gamma, vectors,
            Implies(Call("IsForwardLevels", a, g),
                Implies(Call("IsForwardLevels", transpose, gamma), equivalence))));
        Formula body = AllIn(n, Seq(Mathbb, Grp(F.Id("N"))), AllIn(a, matrices,
            Implies(nonneg, Implies(diag, Implies(Call("WeaklyConnected", a), conclusion)))));
        return Disp(new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff,
            Parenthesized(body)));
    }
}
