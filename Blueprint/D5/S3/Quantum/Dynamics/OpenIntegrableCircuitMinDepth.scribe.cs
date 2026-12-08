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
        "For the open-boundary integrable quantum circuits of Garcia Fernandez, Paletta and Retore, the least depth over the configurations with kappa of the N sites carrying -kappa is floor(N/(kappa + 1)) + 1 whenever 1 <= kappa and 2 kappa <= N. The depth of each fixed placement is one plus its longest constant-sign edge run, the minimum for all feasible cardinalities is floor(N/(min(kappa,N-kappa)+1))+1, and the optimum is unique exactly when min(kappa,N-kappa)+1 divides N+1.",
        H("The minimum depth of open integrable circuits"),
        Blocks(
            Node("result", "Minimum depth", ResultFormula(),
                "Read the circuit of a set S of sites as the path of sites 0, 1, ..., N, with site 0 for the boundary gate K1, site N for KN and site k in between for U_k: the circuit lists these gates in the order of the sites outside S decreasing, then 0, then the sites of S increasing, and two gates share a site of the chain exactly when their sites are consecutive. So the circuit fits in L layers exactly when some labelling of the sites 0, ..., N by numbers below L increases along each step from k to k + 1 with k + 1 in S and decreases along each other step. Along a run of consecutive steps outside S the labels decrease, and each of the |S| steps into S can raise the label by at most L - 1, which forces N < (|S| + 1) L; hence the depth is at least floor(N/(kappa + 1)) + 1. Conversely, cutting the sites 1, ..., N into kappa + 1 runs of length at most floor(N/(kappa + 1)) separated by the kappa sites of S gives a labelling below floor(N/(kappa + 1)) + 1, by induction on kappa.",
                "result", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("path-layers", "Exact precedence bridge", PathLayersFormula(),
                "For positive N, index the spatial gate positions by the path vertices 0 through N. The gate list fits in L layers exactly when there is a labeling of these vertices with values below L that increases across each edge j in S and decreases across each edge j outside S. The gate list uses only membership on 1 through N, so the equivalence allows elements of S outside the chain.",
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
                "minDepth_all", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("unique-optimizer", "Unique optimum criterion", UniqueFormula(),
                "Put s = min(kappa,N-kappa) and q = floor(N/(s+1)). For the minority marked set, the saturated case N = s(q+1)+q forces equality in the cumulative layer bound at every vertex. Each marked edge then enters layer q, each unmarked edge lowers the layer by one, and the marked sites are exactly the positive multiples of q+1. If there is slack and q >= 2, balanced prefixes can be extended by a last marked edge followed by either q or q-1 unmarked edges. These choices yield distinct maximum marked sites and attain the same cap. If q = 1 with slack, the two sign counts tie, and complementing an optimizer gives a distinct optimizer. Complement exchanges the two cardinalities bijectively, and the zero minority case has a single placement.",
                "unique_optimizer_iff", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("unique-placement", "Explicit unique placement", PlacementFormula(),
                "OptimalPlacement(N,kappa,S) requires S to be a subset of 1 through N, to have cardinality kappa, and to attain minDepth(N,kappa). If s+1 divides N+1, let P be the set of positive multiples of q+1 within the chain. The unique placement is P when kappa <= N-kappa, and the chain complement of P otherwise. At N = 8 and kappa = 2 it is {3,6} of depth 3; at N = 11 and kappa = 2 it is {4,8} of depth 4. At N = 11 the clustered placement {2,3} has a longest unmarked run of 8 edges and depth 9.",
                "optimizer_eq_of_dvd", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source))),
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

    private static Formula Dvd(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Divides, right);
    private static Formula Sub(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Exists(string variable, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(variable), domain, body);
    private static Formula UniqueFormula()
    {
        Formula n = F.Id("N"), k = F.Id("kappa"), s = F.Id("S"), t = F.Id("T");
        Formula unique = Exists("S", ChainSets(), And(Call("OptimalPlacement", n, k, s),
            All("T", ChainSets(), Implies(Call("OptimalPlacement", n, k, t), Equal(t, s)))));
        return Disp(All("N", Naturals(), All("kappa", Naturals(), Implies(AtMost(k, n),
            Iff(unique, Dvd(Add(Call("min", k, Sub(n, k)), D(1)), Add(n, D(1))))))));
    }
    private static Formula PlacementFormula()
    {
        Formula n = F.Id("N"), k = F.Id("kappa"), s = F.Id("S");
        Formula minority = Call("min", k, Sub(n, k));
        Formula p = Call("Multiples", n, Add(new Formula.Floor(new Formula.Fraction(n, Add(minority, D(1)))), D(1)));
        Formula placement = And(Implies(AtMost(k, Sub(n, k)), Equal(s, p)),
            Implies(new Formula.Relation(Sub(n, k), FormulaRelationOperator.LessThan, k),
                Equal(s, Call("Complement", n, p))));
        return Disp(All("N", Naturals(), All("kappa", Naturals(), All("S", ChainSets(),
            Implies(And(AtMost(k, n), And(Call("OptimalPlacement", n, k, s),
                Dvd(Add(minority, D(1)), Add(n, D(1))))), placement)))));
    }
    private static Formula ResultFormula()
    {
        Formula n = F.Id("N"), k = F.Id("kappa");
        return Disp(All("N", Naturals(), All("kappa", Naturals(), Implies(
            And(AtMost(D(1), k), AtMost(Times(D(2), k), n)),
            Equal(Call("minDepth", n, k), Add(new Formula.Floor(new Formula.Fraction(n, Add(k, D(1)))), D(1)))))));
    }
}
