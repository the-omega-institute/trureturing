using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class OpenIntegrableCircuitMinDepthDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Quantum/garciafernandez2026openqc");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For the open-boundary integrable quantum circuits of Garcia Fernandez, Paletta and Retore, the least depth over the configurations with kappa of the N sites carrying -kappa is floor(N/(kappa + 1)) + 1 whenever 1 <= kappa and 2 kappa <= N. The depth of each fixed placement is one plus its longest constant-sign edge run, and the minimum for all feasible cardinalities is floor(N/(min(kappa,N-kappa)+1))+1.",
        H("The minimum depth of open integrable circuits"),
        Blocks(
            Node("result", "Minimum depth", ResultFormula(),
                "Read the circuit of a set S of sites as the path of sites 0, 1, ..., N, with site 0 for the boundary gate K1, site N for KN and site k in between for U_k: the circuit lists these gates in the order of the sites outside S decreasing, then 0, then the sites of S increasing, and two gates share a site of the chain exactly when their sites are consecutive. So the circuit fits in L layers exactly when some labelling of the sites 0, ..., N by numbers below L increases along each step from k to k + 1 with k + 1 in S and decreases along each other step. Along a run of consecutive steps outside S the labels decrease, and each of the |S| steps into S can raise the label by at most L - 1, which forces N < (|S| + 1) L; hence the depth is at least floor(N/(kappa + 1)) + 1. Conversely, cutting the sites 1, ..., N into kappa + 1 runs of length at most floor(N/(kappa + 1)) separated by the kappa sites of S gives a labelling below floor(N/(kappa + 1)) + 1, by induction on kappa.",
                "result", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("path-layers", "Exact precedence bridge", PathLayersFormula(),
                "For positive N, the gate list is ordered by the path vertices 0 through N. The path label of a gate fits below L exactly when it increases across each edge j in S and decreases across each edge j outside S. This also applies to sets with elements outside the chain, since the gate list uses only membership on 1 through N.",
                "runsIn_iff_pathLayers", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("run-cap", "Constant-sign interval cap", RunCapFormula(true),
                "RunCap(N,S,L) requires b-a < L for every interval 0 <= a <= b <= N on which all edges j with a < j <= b belong to S or all are outside S. A constant-sign interval gives an ordered chain of b-a+1 gates. For the converse, at vertex i assign the maximum of the length of the marked suffix ending at i and the length of the unmarked prefix starting at i. These values obey the required strict inequalities and remain below L. At N=0, the actual two boundary gates act on distinct nominal sites and both fit in layer zero. The empty interval requires L > 0.",
                "runsIn_iff_runCap", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("depth-cap", "Exact individual depth", RunCapFormula(false),
                "The depth is attained, since the original sequential list always admits a schedule. Hence depth <= L is equivalent to RunCap(N,S,L), which gives exactly one plus the longest constant-sign run measured in edges, including depth one at N=0.",
                "depth_le_iff_runCap", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("complement", "Complement symmetry", ComplementFormula(),
                "Complementing membership on the chain interchanges the signs of all edges and preserves the constant-sign intervals, so the actual circuit depth is unchanged.",
                "depth_complement", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("all-cardinalities", "Minimum for all cardinalities", AllCardinalitiesFormula(),
                "For kappa <= N, complementing the marked sites exchanges kappa and N-kappa. Apply the restricted minimum theorem to the smaller positive cardinality. When that cardinality is zero, the entire chain is a single constant-sign run of N edges.",
                "minDepth_all", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source))),
        []));

    private static DocumentBlock Node(
        string id, string title, Formula formula, string prose,
        string declaration, DescribeRole role, AssessedProvenance provenance) =>
        Describe.Lean(
            DescribeId.Create("openqc-mindepth-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(formula), provenance,
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Named(name), [.. arguments]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Add(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula All(string variable, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(variable), domain, body);

    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula ChainSets() => Call("Finset", Naturals());
    private static Formula ProfileFormula(Func<Formula, Formula, Formula, Formula> body)
    {
        Formula n = F.Id("N"), s = F.Id("S"), l = F.Id("L");
        return Disp(All("N", Naturals(), All("S", ChainSets(), All("L", Naturals(), body(n, s, l)))));
    }
    private static Formula PathLayersFormula() => ProfileFormula((n, s, l) =>
        Implies(AtMost(D(1), n), Iff(Call("RunsIn", n, Call("circuit", n, s), l),
            Call("PathLayers", n, s, l))));
    private static Formula RunCapFormula(bool schedule) => ProfileFormula((n, s, l) =>
        Iff(schedule ? Call("RunsIn", n, Call("circuit", n, s), l) :
            AtMost(Call("depth", n, Call("circuit", n, s)), l), Call("RunCap", n, s, l)));
    private static Formula ComplementFormula()
    {
        Formula n = F.Id("N"), s = F.Id("S");
        return Disp(All("N", Naturals(), All("S", ChainSets(),
            Equal(Call("depth", n, Call("circuit", n, Call("Complement", n, s))),
                Call("depth", n, Call("circuit", n, s))))));
    }
    private static Formula AllCardinalitiesFormula()
    {
        Formula n = F.Id("N"), k = F.Id("kappa");
        Formula minority = Call("min", k, new Formula.Binary(n, FormulaBinaryOperator.Subtract, k));
        return Disp(All("N", Naturals(), All("kappa", Naturals(), Implies(AtMost(k, n),
            Equal(Call("minDepth", n, k), Add(new Formula.Floor(new Formula.Fraction(n, Add(minority, D(1)))), D(1)))))));
    }

    private static Formula ResultFormula()
    {
        Formula n = F.Id("N"), k = F.Id("kappa");
        return Disp(All("N", Naturals(), All("kappa", Naturals(), Implies(
            And(AtMost(D(1), k), AtMost(Times(D(2), k), n)),
            Equal(Call("minDepth", n, k), Add(new Formula.Floor(new Formula.Fraction(n, Add(k, D(1)))), D(1)))))));
    }
}
