using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class HooshmandG1RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Additive/HooshmandG1Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/hooshmand2026infinitesubfactors");
    private static readonly Formula A = F.Id("A");
    private static readonly Formula B = F.Id("B");
    private static readonly Formula C = F.Id("C");
    private static readonly Formula G = F.Id("G");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula K = F.Id("k");
    private static readonly Formula Cardinal = Seq(Name("Cardinal"), Sp, F.Id("u"));
    private static readonly Formula AlephZero = new Formula.Subscript(Name("aleph"), D(0));
    private static readonly Formula Subsets = Call("Set", G);
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rational parabola has left difference length two and two infinite right subindices.",
        H("Hooshmand's §1.4(g1)"),
        Blocks(
            Definition("leftDiff", "Left differences", ForSubset(Eq(Call("leftDiff", A), Difference(A))),
                "The product A⁻¹A uses pointwise set inversion and multiplication."),
            Definition("iter", "Iterated left differences", ForSubset(Iteration()),
                "The zeroth iterate is A. Each successor applies left differences to the preceding subset."),
            Definition("positiveUnion", "Union of positive iterates", ForSubset(PositiveUnion()),
                "The paper takes the union from index one onward."),
            Definition("direct", "Unique product representations", ForSubsets(Direct()),
                "The domain is the product of the subtypes A and B. Injectivity is exactly uniqueness of the ordered representation of an element of AB."),
            Node("direct_iff_no_collision", "Collision criterion for right products", Collision(),
                "For any group and subsets A and B, the ordered multiplication map on A × B is injective exactly when b c⁻¹ ∈ A⁻¹A implies b = c for all b, c ∈ B. "
                + "Given an equality a b = a′ c, multiplying by a⁻¹ on the left and c⁻¹ on the right gives b c⁻¹ = a⁻¹a′. "
                + "Conversely, such an expression for b c⁻¹ yields a b = a′ c. Eq. (1) states the paper’s criterion for nonempty subsets.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Definition("rightSubfactor", "Inclusion-maximal direct subset", ForSubsets(RightSubfactor()),
                "A right subfactor is a subset B giving a direct product AB and maximal under inclusion among subsets with that property."),
            Definition("cardinalSpectrum", "Cardinalities of right subfactors", ForSubset(Spectrum()),
                "Each element is the cardinality of the subtype of one actual right subfactor."),
            Definition("upperRight", "Right upper subindex",
                ForSubset(Eq(Call("upperRight", A), Call("sSup", Call("cardinalSpectrum", A)))),
                "The supremum is over the right subfactor cardinalities."),
            Definition("lowerRight", "Right lower subindex",
                ForSubset(Eq(Call("lowerRight", A), Call("sInf", Call("cardinalSpectrum", A)))),
                "The infimum is over the same set of cardinalities."),
            Definition("claim", "Finite difference length and right subindices", Eq(Call("claim"), Par(Claim())),
                "The quantifiers are over groups on types in universe zero and over all their subsets. "
                + "The least stabilization index is a natural number when consecutive iterates agree at any finite index. "
                + "If A is empty, every iterate is empty by induction, whereas the group contains its identity. Thus the hypothesis about the positive union enforces the source’s nonemptiness condition. "
                + "A cardinal is finite exactly when it is below ℵ₀."),
            Node("result", "The rational parabola refutes the implication", new Formula.Not(Call("claim")),
                "Take the additive rational plane, viewed as a multiplicative group, and the graph of t ↦ t². "
                + "A left difference with first coordinate d has second coordinate (t + d)² − t². "
                + "The translated square criterion in HooshmandProblem214b.exists_add_sq_sub_sq_eq_iff gives every second coordinate for d ≠ 0, and gives zero at d = 0. "
                + "The difference of this region with itself is the entire plane. For each d one can choose r from 1 and 2 with d + r ≠ 0, and use the difference of (d + r, e) and (r, 0). "
                + "The point (1, 0) distinguishes the first iterate from the parabola. The point (0, 1) distinguishes the second from the first. "
                + "Every later iterate is the full plane, so the positive union is the full plane and the least stabilization index is two. "
                + "Multiplicative product collisions occur whenever distinct choices have different first coordinates. "
                + "At a fixed first coordinate the only possible collision comes from equal choices. Thus the maximal direct subsets are exactly the full vertical fibers. "
                + "Each is in bijection with ℚ, so the actual cardinal spectrum is the singleton {ℵ₀} and its supremum and infimum both equal ℵ₀.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source), new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hooshmand-2026-g1-refutation"), ResolutionKind.Refuted))),
        []));

    private static DocumentBlock Definition(string name, string title, Formula statement, string prose) =>
        Node(name, title, statement, prose, DescribeRole.Definition, AssessedProvenance.FromLiterature(Source));

    private static DocumentBlock Node(string name, string title, Formula statement, string prose, DescribeRole role,
        AssessedProvenance provenance, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("hooshmand-g1-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Name(string value) => Seq(Operatorname, Grp(F.Id(value)));
    private static Formula Call(string name, params Formula[] args) =>
        args.Length == 0 ? Name(name) : new Formula.Apply(Name(name), [.. args]);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Bind(Formula q, Formula x, Formula type, Formula body) =>
        Seq(q, Sp, Par(Seq(x, Colon, Sp, type)), Comma, Sp, body);
    private static Formula All(Formula x, Formula type, Formula body) => Bind(Forall, x, type, body);
    private static Formula Some(Formula x, Formula type, Formula body) => Bind(Exists, x, type, body);
    private static Formula InGroup(Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(G, Colon, Sp, type)), Sp,
            OpenBracket, Call("Group", G), CloseBracket, Comma, Sp, body);
    private static Formula ForSubset(Formula body) =>
        InGroup(Seq(Name("Type"), Sp, F.Id("u")), All(A, Subsets, body));
    private static Formula ForSubsets(Formula body) =>
        ForSubset(All(B, Subsets, body));
    private static Formula Eq(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Lt(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.LessThan, y);
    private static Formula SubsetOf(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.SubsetOf, y);
    private static Formula Member(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.MemberOf, y);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(Par(x), FormulaLogicOperator.And, Par(y));
    private static Formula Or(Formula x, Formula y) => new Formula.Logic(Par(x), FormulaLogicOperator.Or, Par(y));
    private static Formula Imp(Formula x, Formula y) => new Formula.Logic(Par(x), FormulaLogicOperator.Implies, Par(y));
    private static Formula Equivalent(Formula x, Formula y) =>
        new Formula.Logic(x, FormulaLogicOperator.Iff, Par(y));
    private static Formula Next(Formula value) => new Formula.Binary(value, FormulaBinaryOperator.Add, D(1));
    private static Formula Iter(Formula index) => Call("iter", A, index);
    private static Formula Difference(Formula subset) =>
        new Formula.Binary(new Formula.Power(subset, Seq(Minus, D(1))), FormulaBinaryOperator.Multiply, subset);
    private static Formula SetOf(Formula x, Formula type, Formula body) =>
        Seq(OpenBrace, x, Colon, Sp, type, Sp, Mid, Sp, body, CloseBrace);
    private static Formula Iteration() =>
        And(Eq(Iter(D(0)), A), All(N, Naturals, Eq(Iter(Next(N)), Call("leftDiff", Iter(N)))));
    private static Formula PositiveUnion()
    {
        var g = F.Id("g");
        return Eq(Call("positiveUnion", A),
            SetOf(g, G, Some(N, Naturals, And(Lt(D(0), N), Member(g, Iter(N))))));
    }

    private static Formula Direct()
    {
        var pair = F.Id("p");
        var first = Seq(pair, Dot, D(1));
        var second = Seq(pair, Dot, D(2));
        var product = new Formula.Binary(Call("val", first), FormulaBinaryOperator.Multiply, Call("val", second));
        var domain = Seq(Call("Subtype", A), Sp, Times, Sp, Call("Subtype", B));
        return Equivalent(Call("direct", A, B), Call("Injective",
            Seq(Lambda, Sp, pair, Colon, Sp, domain, Comma, Sp, product)));
    }

    private static Formula Collision()
    {
        var b = F.Id("b");
        var c = F.Id("c");
        var product = new Formula.Binary(b, FormulaBinaryOperator.Multiply,
            new Formula.Power(c, Seq(Minus, D(1))));
        return ForSubsets(Equivalent(Call("direct", A, B),
            All(b, G, Imp(Member(b, B), All(c, G, Imp(Member(c, B),
                Imp(Member(product, Call("leftDiff", A)), Eq(b, c))))))));
    }

    private static Formula RightSubfactor() =>
        Equivalent(Call("rightSubfactor", A, B), And(Call("direct", A, B),
            All(C, Subsets, Imp(SubsetOf(B, C), Imp(Call("direct", A, C), SubsetOf(C, B))))));

    private static Formula Spectrum()
    {
        var c = F.Id("c");
        return Eq(Call("cardinalSpectrum", A), SetOf(c, Cardinal,
            Some(B, Subsets, And(Call("rightSubfactor", A, B), Eq(Seq(Vert, Sp, B, Vert), c)))));
    }

    private static Formula Claim()
    {
        var stops = SetOf(K, Naturals, Eq(Iter(K), Iter(Next(K))));
        return InGroup(Seq(Name("Type"), Sp, D(0)), All(A, Subsets,
            Imp(Eq(Call("positiveUnion", A), Call("univ", G)),
                Imp(Some(N, Naturals, Call("IsLeast", stops, N)),
                    Or(Lt(Call("upperRight", A), AlephZero), Lt(Call("lowerRight", A), AlephZero))))));
    }
}
