using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.AyyerSingla;

internal sealed class SquarefreeDenominatorsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/StatisticalMechanics/ayyersingla2019randommotion");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The stationary probabilities on a squarefree residue ring have sharp rational and integral common denominators.",
        H("The squarefree stationary denominators"),
        Blocks(
            Node("squarefreeCRT", "Chinese remainder coordinates", Crt(),
                "The index set is the set of prime factors of m. Each coordinate is the canonical reduction modulo its prime, and the equivalence preserves the ring operations. The index set is empty when m equals one.", DescribeRole.Definition),
            Node("squarefree_support_moment", "The support-moment balance equation", Moment(),
                "For S a subset of the prime factors, m(S) is the product of the selected primes and u(S) the product of their predecessors. The moment is the mass of states nonzero at every selected Chinese remainder coordinate. The empty moment is one.", DescribeRole.Theorem),
            Node("Clears", "Polynomial clearing over a coefficient ring", Clearing(),
                "A clearer D has one polynomial numerator N for each state. Both are evaluated through the same coefficient map f, and the identity holds for every stationary vector throughout the parameter interval.", DescribeRole.Definition),
            Node("rationalDenominator", "The monic linear-factor product", Rational(),
                "The product contains every nonempty prime subset, including the full prime set when it is nonempty. The factor for S is X minus the root one minus m(S) divided by u(S).", DescribeRole.Definition),
            Node("integralDenominator", "The primitive factors with the full-set content", Integral(),
                "Write L(S) for m(S) minus u(S) plus u(S) times X. Its content is the gcd of m(S) and u(S). Multiply the primitive factors for the nonempty subsets and scale the product by the content of the full prime set.", DescribeRole.Definition),
            Node("squarefree_denominators", "Sharp rational and integral clearing", Result(),
                "After common coordinates cancel, the largest prime in a symmetric difference distinguishes the ratios m(S) divided by u(S). Evaluating the cleared support-moment identity at its nonzero root forces each monic factor into any rational clearer. Descending through support classes recovers point probabilities from the moments, using the number of states in each class. Every content divides the full-set content, so the integral product clears these point probabilities. At the unit state the stationary probability is a divided by the full-set factor. Comparing coefficients forces its content into every integral clearer. Gauss's lemma supplies divisibility by the primitive product after taking out this content.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string name, string title, Formula formula, string text,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("ayyer-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(formula),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(text))), role, resolution);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Reg(string name) => Seq(Mathbb, Grp(F.Id(name)));
    private static Formula Poly(Formula r) => Seq(r, OpenBracket, F.Id("X"), CloseBracket);
    private static Formula All(string x, Formula t, Formula b) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(x), t, b);
    private static Formula Ex(string x, Formula t, Formula b) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(x), t, b);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula Eq(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula Lt(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Dvd(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Divides, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Arr(Formula a, Formula b) => new Formula.TypeArrow(a, b);
    private static Formula Zmod(Formula m) => Call("ZMod", m);
    private static Formula Modulus(Formula body) => All("m", Reg("N"), body);
    private static Formula Squarefree(Formula body) => Modulus(Imp(Call("Squarefree", F.Id("m")), body));

    private static Formula Crt()
    {
        Formula m = F.Id("m"), p = F.Id("p");
        var domain = Call("primeFactors", m);
        var product = Seq(Prod, Underscore, Grp(Seq(p, Sp, InMacro, Sp, domain)), Sp, Zmod(p));
        return Disp(Squarefree(Seq(Call("squarefreeCRT", m), Sp, Colon, Sp, Zmod(m),
            Sp, Equiv, Sp, product)));
    }

    private static Formula Moment()
    {
        Formula m = F.Id("m"), a = F.Id("a"), pi = F.Id("pi"), s = F.Id("S");
        var c = Div(Call("u", s), Call("m", s));
        var mu = Call("supportMoment", m, s, pi);
        var equation = Eq(Mul(Sub(D(1), Mul(Sub(D(1), a), c)), mu), Mul(a, c));
        return Disp(Squarefree(All("a", Reg("R"), All("pi", Arr(Zmod(m), Reg("R")),
            All("S", Call("Finset", Call("primeFactors", m)),
                Imp(Call("Stationary", a, pi), equation))))));
    }

    private static Formula Clearing()
    {
        Formula r = F.Id("R"), a = F.Id("A"), f = F.Id("f"), d = F.Id("D"), n = F.Id("N");
        Formula t = F.Id("t"), p = F.Id("pi"), x = F.Id("x");
        var equation = Eq(Mul(Call("eval", f, t, d), App(p, x)), Call("eval", f, t, n));
        var range = And(Lt(D(0), t), Le(t, D(1)));
        var cleared = All("x", r, Ex("N", Poly(a), All("t", Reg("R"), All("pi", Arr(r, Reg("R")),
            Imp(And(range, Call("Stationary", t, p)), equation)))));
        var body = new Formula.Logic(Call("Clears", r, a, f, d), FormulaLogicOperator.Iff, cleared);
        return Disp(All("R", F.Id("Type"), All("A", F.Id("Type"), Seq(
            OpenBracket, Call("CommRing", r), CloseBracket, Sp,
            OpenBracket, Call("Fintype", r), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", r), CloseBracket, Sp,
            OpenBracket, Call("CommRing", a), CloseBracket, Sp,
            All("f", Call("RingHom", a, Reg("R")), All("D", Poly(a), body))))));
    }

    private static Formula Product(Formula body)
    {
        Formula m = F.Id("m"), s = F.Id("S");
        return Seq(Prod, Underscore, Grp(Seq(s, Sp, InMacro, Sp, Call("nonemptySubsets", Call("primeFactors", m)))),
            Sp, body);
    }

    private static Formula Rational()
    {
        Formula m = F.Id("m"), s = F.Id("S");
        var factor = Add(Sub(F.Id("X"), D(1)), Div(Call("m", s), Call("u", s)));
        return Disp(Modulus(Eq(Call("rationalDenominator", m), Product(Seq(Open, factor, Close)))));
    }

    private static Formula Integral()
    {
        Formula m = F.Id("m"), s = F.Id("S");
        var primes = Call("primeFactors", m);
        var factors = Product(Call("primitivePart", Call("L", s)));
        return Disp(Modulus(Eq(Call("integralDenominator", m),
            Mul(Call("gcd", Call("m", primes), Call("u", primes)), factors))));
    }

    private static Formula Result()
    {
        Formula m = F.Id("m"), d = F.Id("D");
        var q = Call("rationalDenominator", m);
        var z = Call("integralDenominator", m);
        Formula Over(string coefficients, Formula polynomial) =>
            Call("Clears", Zmod(m), Reg(coefficients), Call("cast", Reg(coefficients)), polynomial);
        return Disp(Squarefree(And(Call("Monic", q),
            And(Over("Q", q), And(All("D", Poly(Reg("Q")), Imp(Over("Q", d), Dvd(q, d))),
                And(Lt(D(0), Call("leadingCoeff", z)),
                    And(Over("Z", z), All("D", Poly(Reg("Z")), Imp(Over("Z", d), Dvd(z, d))))))))));
    }
}
