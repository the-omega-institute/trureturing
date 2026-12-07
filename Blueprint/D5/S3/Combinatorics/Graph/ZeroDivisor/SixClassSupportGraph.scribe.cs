using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor;

internal sealed class SixClassSupportGraphDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.";
    private static readonly LibraryNoteRef MaZhang =
        LibraryNoteRef.Create("D5/L/ArithUnits/mazhang2026threefield");
    private static readonly LibraryNoteRef Rather =
        LibraryNoteRef.Create("D5/L/ArithUnits/rather2024independentdomination");

    private static DocumentBlock Entry(
        string declaration, string id, string title, string text, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(F.Disp(Statement(declaration))), Provenance(declaration),
            Blocks(Paragraph(Text(text))), role);

    private static AssessedProvenance Provenance(string declaration) => declaration switch
    {
        "prime_triple_independent_domination_shape" => AssessedProvenance.FromLiterature(Rather),
        "H" or "adj_iff_disjoint" or "maximal_independent_iff" or
            "independent_domination_polynomial" or "well_covered_iff" or "induced_claw" =>
            AssessedProvenance.FromLiterature(MaZhang),
        _ => AssessedProvenance.FromRepo()
    };

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four maximal independent sets, their polynomial and a specified induced claw in the six-class support graph.",
        H("The six-class support graph"),
        Blocks(
            Paragraph(Text("The support graph is defined by Ma and Zhang, Strict log-concavity for Rather’s three-prime "
                + "zero-divisor problem and three-field products, section 1. The maximal independent sets are given by "
                + "the independent domination corollary in section 4. Rather gives the prime-triple support decomposition "
                + "in Theorem 4.1 of arXiv:2606.04789v1, printed pages 18–20. "
                + "https://doi.org/10.5281/zenodo.24647405")),
            Entry("Vertex", "six-class-vertices", "Six tagged vertex classes",
                "The singleton classes have sizes a, b and c. The two-coordinate classes missing coordinates 1, 2 and 3 "
                + "have sizes bc, ac and ab. A vertex consists of its class tag and a finite index within that class.",
                DescribeRole.Definition),
            Entry("H", "six-class-graph", "The graph H(a,b,c)",
                "Two singleton vertices are adjacent when their tags differ. A two-coordinate vertex is adjacent exactly "
                + "to the singleton vertices indexed by its missing coordinate.", DescribeRole.Definition),
            Entry("support", "six-class-support", "Support of a vertex",
                "The singleton tag gives the occupied coordinate. The two-coordinate tag gives the omitted coordinate.",
                DescribeRole.Definition),
            Entry("adj_iff_disjoint", "six-class-disjoint-adjacency", "Adjacency by disjointness",
                "Number the source coordinates 1, 2 and 3 as Lean indices 0, 1 and 2. Edges join vertices with disjoint "
                + "supports.", DescribeRole.Theorem),
            Entry("pairVertices", "six-class-pair-vertices", "The two-coordinate set",
                "Take every vertex with a two-coordinate support.", DescribeRole.Definition),
            Entry("starVertices", "six-class-star-vertices", "A full coordinate star",
                "For a fixed coordinate, take every vertex whose support contains it.", DescribeRole.Definition),
            Entry("maximal_independent_iff", "six-class-maximal-classification", "Classification of maximal independent sets",
                "The two-coordinate classes form an independent set. A singleton on coordinate i has a neighbor "
                + "in the two-coordinate class that omits i. An independent set containing a singleton "
                + "lies in that singleton’s coordinate star, and the same singleton is adjacent to every "
                + "vertex outside the star. Maximality therefore fills the corresponding set.", DescribeRole.Theorem),
            Entry("maximalIndependentSets", "six-class-maximal-equivalence", "Exactly four maximal independent sets",
                "The empty option selects the two-coordinate set. Each coordinate selects its full star. "
                + "The singleton classes are nonempty and distinguish these four sets even when some class sizes agree.",
                DescribeRole.Definition),
            Entry("independentDominationPolynomial", "six-class-domination-enumerator", "Independent domination polynomial",
                "Each independent dominating set contributes a monomial whose exponent is its cardinality. A set is "
                + "independent and dominating exactly when it is maximal among independent sets.", DescribeRole.Definition),
            Entry("independent_domination_polynomial", "six-class-domination-formula", "The four monomials",
                "The all-pair set has size ab+ac+bc. The stars have sizes a+ab+ac, b+ab+bc and c+ac+bc. "
                + "Repeated exponents add their contributions. At (1,1,1) the polynomial is four times the cube of X.",
                DescribeRole.Theorem),
            Entry("well_covered_iff", "six-class-well-covered", "The well-covered triple",
                "Equality of the sizes of the all-pair set and the first star forces bc=a. For positive ordered weights "
                + "this requires a=b=c=1. At that triple each of the four sets has size three.", DescribeRole.Theorem),
            Entry("coeffUnimodal", "six-class-unimodality", "Weak unimodality through the degree",
                "The coefficients increase weakly to a mode and decrease weakly from the mode to the degree.",
                DescribeRole.Definition),
            Entry("coeffWeakLogConcave", "six-class-log-concavity", "Weak log-concavity through the degree",
                "At each interior index the coefficient squared bounds the product of its neighbors. Internal zeros are included.",
                DescribeRole.Definition),
            Entry("prime_triple_independent_domination_shape", "six-class-prime-domination-shape", "Shape at prime-triple weights",
                "For ordered distinct primes p, q and r, substitute p-1, q-1 and r-1 for a, b and c. There is a zero "
                + "between the first two supported exponents, and no adjacent exponents are both supported. The only "
                + "obstruction to weak log-concavity is a supported pair at distance two. The upper exponents differ "
                + "in absolute value by |c-ab|. A distance of two from the second to the all-pair exponent forces a=1 "
                + "and c=b+2, which also gives upper exponents at distance two. When the upper exponents coincide, "
                + "both monomials contribute to that coefficient. This is Rather’s Proposition 2.5 and equation (2.3), "
                + "with the gap and collision cases included. https://arxiv.org/abs/2401.02559v1", DescribeRole.Theorem),
            Entry("clawSupports", "six-class-claw-supports", "The support profile of an embedded claw",
                "Read the support at each embedded vertex, starting with the center.", DescribeRole.Definition),
            Entry("induced_claw", "six-class-induced-claw", "The specified induced claw",
                "For a positive ordered triple other than (1,1,1), ac is at least two. A vertex of support {2} is the center. "
                + "One vertex of support {1} and two distinct vertices of support {1,3} are the leaves. The leaf supports "
                + "all contain coordinate 1. The graph embedding preserves and reflects adjacency.", DescribeRole.Theorem))));

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);

    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula HasType(Formula term, Formula type) =>
        F.Seq(term, F.Colon, F.Sp, type);

    private static Formula Weights(Formula body) =>
        All("a", Id("Nat"), All("b", Id("Nat"), All("c", Id("Nat"), body)));

    private static Formula Power(Formula exponent) => new Formula.Power(Id("X"), exponent);

    private static Formula Statement(string declaration)
    {
        var a = Id("a");
        var b = Id("b");
        var c = Id("c");
        var u = Id("u");
        var v = Id("v");
        var t = Id("T");
        var i = Id("i");
        var e = Id("e");
        var graph = Call("H", a, b, c);
        var vertices = Call("Vertex", a, b, c);
        var sets = Call("Set", vertices);
        var coordinates = Call("Fin", Num(3));
        var sources = Call("Fin", Num(4));
        var supportType = Call("Finset", coordinates);
        var polynomials = Call("Polynomial", Id("Nat"));
        var pair = Call("pairVertices", a, b, c);
        var star = Call("starVertices", a, b, c, i);
        var maximal = Call("MaximalIndependent", graph, t);
        var positive = And(Less(Num(0), a), And(Less(Num(0), b), Less(Num(0), c)));
        var ordered = And(AtMost(Num(1), a), And(AtMost(a, b), AtMost(b, c)));
        var allOnes = And(Equal(a, Num(1)), And(Equal(b, Num(1)), Equal(c, Num(1))));
        var claw = Call("GraphEmbedding", Call("starGraph", sources, Num(0)), graph);
        var ab = Multiply(a, b);
        var ac = Multiply(a, c);
        var bc = Multiply(b, c);
        var p = Id("p");
        var q = Id("q");
        var r = Id("r");
        var pa = Subtract(p, Num(1));
        var qb = Subtract(q, Num(1));
        var rc = Subtract(r, Num(1));
        var d = Call("independentDominationPolynomial", Call("H", pa, qb, rc));

        return declaration switch
        {
            "Vertex" => Weights(HasType(vertices, Id("Type"))),
            "H" => Weights(HasType(graph, Call("SimpleGraph", vertices))),
            "support" => Weights(All("u", vertices, HasType(Call("support", u), supportType))),
            "pairVertices" => Weights(HasType(pair, sets)),
            "starVertices" => Weights(All("i", coordinates, HasType(star, sets))),
            "adj_iff_disjoint" => Weights(All("u", vertices, All("v", vertices,
                Iff(Call("Adj", graph, u, v), Call("Disjoint", Call("support", u), Call("support", v)))))),
            "maximal_independent_iff" => Weights(Implies(positive, All("T", sets,
                Iff(maximal, new Formula.Logic(Equal(t, pair), FormulaLogicOperator.Or,
                    Exists("i", coordinates, Equal(t, star))))))),
            "maximalIndependentSets" => Weights(Implies(positive, F.Seq(
                Call("Option", coordinates), F.Sp, F.Equiv, F.Sp,
                Call("MaximalIndependentSets", graph)))),
            "clawSupports" => Weights(All("e", claw, HasType(Call("clawSupports", e),
                new Formula.TypeArrow(sources, supportType)))),
            "induced_claw" => Weights(Implies(And(ordered, new Formula.Not(allOnes)),
                Exists("e", claw, Equal(Call("clawSupports", e), Call("vector",
                    new Formula.SetLiteral([Num(1)]), new Formula.SetLiteral([Num(0)]),
                    new Formula.SetLiteral([Num(0), Num(2)]), new Formula.SetLiteral([Num(0), Num(2)])))))),
            "independentDominationPolynomial" => All("V", Id("Type"), All("G", Call("SimpleGraph", Id("V")),
                F.Seq(F.OpenBracket, Call("Finite", Id("V")), F.CloseBracket, F.Sp,
                    HasType(Call("independentDominationPolynomial", Id("G")), polynomials)))),
            "independent_domination_polynomial" => Weights(Implies(positive,
                Equal(Call("independentDominationPolynomial", graph), Add(
                    Add(Power(Add(Add(ab, ac), bc)), Power(Add(Add(a, ab), ac))),
                    Add(Power(Add(Add(b, ab), bc)), Power(Add(Add(c, ac), bc))))))),
            "well_covered_iff" => Weights(Implies(ordered,
                Iff(All("T", sets, All("U", sets,
                    Implies(And(maximal, Call("MaximalIndependent", graph, Id("U"))),
                        Equal(Call("card", t), Call("card", Id("U")))))), allOnes))),
            "coeffUnimodal" => All("D", polynomials, HasType(Call("coeffUnimodal", Id("D")), Id("Prop"))),
            "coeffWeakLogConcave" => All("D", polynomials,
                HasType(Call("coeffWeakLogConcave", Id("D")), Id("Prop"))),
            "prime_triple_independent_domination_shape" => All("p", Id("Nat"), All("q", Id("Nat"),
                All("r", Id("Nat"), Implies(And(Call("Prime", p), And(Call("Prime", q),
                    And(Call("Prime", r), And(Less(p, q), Less(q, r))))),
                    And(new Formula.Not(Call("coeffUnimodal", d)),
                        Iff(Call("coeffWeakLogConcave", d),
                            And(NotEqual(Add(rc, Num(2)), Multiply(pa, qb)),
                                NotEqual(Add(Multiply(pa, qb), Num(2)), rc)))))))),
            _ => throw new ArgumentOutOfRangeException(nameof(declaration))
        };
    }
}
