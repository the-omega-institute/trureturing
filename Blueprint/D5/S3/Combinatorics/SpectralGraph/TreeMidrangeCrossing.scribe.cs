using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class TreeMidrangeCrossingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/barturenoliveiratrevisan2026midrange");

    public DocumentDefinition Create()
    {
        Formula n = V("n"), p = V("p"), k = V("k"), j = V("j"), t = V("T");
        Formula theta = V("theta"), kappa = V("kappa"), alpha = V("alpha"), alpha0 = V("alpha0");
        Formula delta = V("delta"), epsilon = V("epsilon"), threshold = V("N");
        Formula count = Call("card", V("V"));
        Formula crossing = Call("IsGreatest", Call("crossings", t), alpha0);
        Formula error = new Formula.Absolute(Sub(Sub(D(1), alpha0), Div(D(2), Sub(D(2), Mul(n, theta)))));
        Formula eligible = And(Call("IsTree", t), Lt(p, k));
        Formula range = And(Lt(D(0), j), Le(j, Call("card", V("V2"))));
        Formula quantitative = Imp(And(eligible, Le(D(5), n)),
            And(range, Imp(And(Lt(D(0), kappa),
                And(Le(D(9), Mul(n, kappa)), Le(D(5, 4), Mul(n, Pow(kappa, 2))))),
                Ex("alpha0", C("Real"), And(crossing,
                    Le(error, Div(D(5, 4), Mul(Pow(kappa, 3), Pow(n, 2)))))))));
        Formula uniform = All("delta", C("Real"), All("epsilon", C("Real"),
            Imp(And(Lt(D(0), delta), Lt(D(0), epsilon)),
                Ex("N", C("Nat"), All("V", C("Type"), All("T", Call("SimpleGraph", V("V")),
                    Imp(And(eligible, Le(threshold, count)),
                        And(range, Imp(Le(theta, Sub(D(0), delta)),
                            Ex("alpha0", C("Real"), And(crossing, Le(error, Div(epsilon, n)))))))))))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "The last midrange crossing is located by the adjacency spectrum of the full degree-two forest.",
            H("The first-order law for a tree"), Blocks(
                Node("midrank", "Increasing midrange rank", "midrank",
                    Eqn(k, Call("ceil", Div(n, D(2)))),
                    "For a finite vertex type V put n equal to its cardinality. The rank k is one-based. A symmetric matrix's decreasing zero-based list gives the same eigenvalue at index n minus k. The list counts all multiplicities.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("leaves", "Number of leaves", "leaves",
                    Eqn(p, Call("card", Call("degreeOneVertices", t))),
                    "A leaf is a vertex of degree one. The deficit j is k minus p.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("forest", "Full induced degree-two forest", "middleForest",
                    Eqn(V("F2"), Call("induce", t, V("V2"))),
                    "The vertex set V₂ contains exactly the vertices of degree two in T. The adjacency on that subtype keeps each edge of T between two such vertices. Acyclicity is inherited from T.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("matrix", "Nikiforov matrix", "alphaMatrix",
                    Eqn(Call("Aalpha", t), Add(Mul(Sub(D(1), alpha), Call("A", t)), Mul(alpha, Call("D", t)))),
                    "A(T) is the real zero-one adjacency matrix and D(T) is the diagonal matrix of degrees. Their combination has mean eigenvalue α(2−2/n), since a tree has n−1 edges, the degree sum is twice the number of edges, and the adjacency diagonal vanishes.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("crossing", "Successful parameters", "crossings",
                    Iff(Call("mem", alpha, Call("crossings", t)), And(And(Le(Div(D(1), D(2)), alpha),
                        Le(alpha, D(1))), Le(Call("lambdaK", Call("Aalpha", t)), Mul(alpha, Sub(D(2), Div(D(2), n)))))),
                    "This is the full success set on the closed interval from one half to one. A greatest element belongs to this set and is an upper bound for every member.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("forest-eigenvalue", "Forest eigenvalue with multiplicity", "forestEigenvalue",
                    Eqn(theta, Call("thetaJ", V("F2"))),
                    "For 1 ≤ j ≤ the forest size, θ is the j-th increasing adjacency eigenvalue, with multiplicity. The decreasing list uses the forest size minus j as its zero-based index.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("quantitative", "Quantitative location of the greatest crossing", "quantitative", quantitative,
                    "For every finite simple tree with the displayed leaf deficit, the degree sum gives at most p−2 vertices of degree at least three. This gives the displayed rank bounds. Put κ=−θ and s=(1−α)/α. The centered matrix divided by α has middle block (2/n)I+sA(F₂). For 0 ≤ s ≤ 1/3 bound a mixed edge by x²/3+3s²y², with x at the outside vertex, and an outside edge by (x²+y²)/3. Summing and using the degrees gives comparison blocks whose outside inertia consists of p negative eigenvalues and all other eigenvalues positive. The two middle comparisons differ from (2/n)I+sA(F₂) by ±6s²I. Counting positive directions supplies both inequalities for the ordered eigenvalue. The parameter 3/(nκ) belongs to the success set, which is closed by continuity. At its smallest s₀, those inequalities and minimality give |2/n−κs₀| ≤ 6s₀². The map s to s/(1+s) does not increase distances on the nonnegative real axis. The map α=1/(1+s) reverses order on the full parameter interval and takes the smallest success to its greatest element α₀.",
                    DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
                Node("result", "Uniform first-order law", "result", uniform,
                    "For each fixed positive δ and each positive tolerance ε, a single N works for all finite vertex types and all eligible simple trees of size at least N. The rank j is valid for each such tree, and under θ ≤ −δ the greatest successful α₀ exists. The quantitative estimate applies once n is at least 5, 9/δ and 54/δ². Its error is bounded by 54/(δ³n²), which is at most ε/n once n is at least 54/(δ³ε). This is Conjecture 7.3.",
                    DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)))));
    }

    private static DocumentBlock Node(string id, string title, string name, Formula formula,
        string prose, DescribeRole role, AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("tree-midrange-crossing-" + id),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(Paragraph(Text(prose))), role);

    private static Formula V(string name) => F.Id(name);
    private static Formula C(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(C(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) => new Formula.Bind(
        FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) => new Formula.Bind(
        FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Eqn(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Pow(Formula a, byte b) => new Formula.Power(a, D(b));
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
}
