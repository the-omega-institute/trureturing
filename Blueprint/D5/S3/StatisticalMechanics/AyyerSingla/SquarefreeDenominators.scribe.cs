using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.AyyerSingla;

internal sealed class SquarefreeDenominatorsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ayyersingla2019randommotion");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The stationary probabilities on a squarefree residue ring have sharp rational and integral common denominators.",
        H("The squarefree stationary denominators"),
        Blocks(
            Node("squarefreeCRT", "Chinese remainder coordinates", Crt(),
                "Each index is a subtype element of Nat.primeFactors m. The type RingEquiv is Lean’s ≃+* type. Each coordinate is the canonical reduction modulo its prime, and the equivalence preserves the ring operations. The index set is empty when m equals one.", DescribeRole.Definition),
            Node("squarefree_support_moment", "The support-moment balance equation", Moment(),
                "The local NeZero m instance uses hm.ne_zero for the finite-ring sums and for Stationary. The selected primes and their natural predecessors are multiplied and cast to the reals. The moment is the mass of states nonzero at every selected Chinese remainder coordinate. The empty moment is one.", DescribeRole.Theorem),
            Node("Clears", "Polynomial clearing over a coefficient ring", Clearing(),
                "A clearer D has one polynomial numerator N for each state. Polynomial.eval₂ evaluates both through the same ring homomorphism f to the reals. For each state the numerator works for every stationary vector throughout the parameter interval.", DescribeRole.Definition),
            Node("rationalDenominator", "The monic linear-factor product", Rational(),
                "The product contains every nonempty prime subset, including the full prime set when it is nonempty. The polynomial factor is X minus the constant polynomial at root S. The root is one minus primeProduct S divided by predecessorProduct S in the rationals.", DescribeRole.Definition),
            Node("integralDenominator", "The primitive factors with the full-set content", Integral(),
                "The polynomial linear S has integer coefficients. Its nonnegative content is the gcd of primeProduct S and predecessorProduct S. The integral denominator multiplies the primitive parts over the nonempty subsets by the constant polynomial at the full-set content.", DescribeRole.Definition),
            Node("squarefree_denominators", "Sharp rational and integral clearing", Result(),
                "After common coordinates cancel, the largest prime in a symmetric difference distinguishes the ratios m(S) divided by u(S). Evaluating the cleared support-moment identity at its nonzero root forces each monic factor into any rational clearer. Descending through support classes recovers point probabilities from the moments, using the number of states in each class. Every content divides the full-set content, so the integral product clears these point probabilities. At the state 1 the stationary probability is a divided by the full-set factor. Comparing coefficients forces its content into every integral clearer. Gauss's lemma supplies divisibility by the primitive product after taking out this content. With the subset sign in the printed product read inclusively, the printed linear-factor product and the monic rational denominator are associates in the rational polynomial ring. The positive-leading integral denominator uses one full-set content multiplier. At modulus 30 the printed product is four times the minimal integral product. At modulus one both normalized denominators are one.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string name, string title, Formula formula, string text,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create("ayyer-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(formula),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(text))), role);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(Qualified(name))), [.. args]);
    private static Formula Qualified(string name) =>
        Seq([.. name.Split('.').SelectMany((part, i) => i == 0
            ? new[] { F.Id(part) }
            : new[] { Dot, F.Id(part) })]);
    private static Formula Eval(Formula f, Formula a, Formula polynomial) =>
        App(Seq(Operatorname, Grp(Qualified("Polynomial.eval")), Underscore, Grp(D(2))),
            f, a, polynomial);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Cast(Formula value, Formula type) => Parenthesized(Seq(value, Sp, Colon, Sp, type));
    private static Formula Typed(Formula value, Formula type) => Seq(value, Sp, Colon, Sp, type);
    private static Formula Let(Formula name, Formula type, Formula value, Formula body) =>
        Seq(TextWord("let"), Sp, Typed(name, type), Sp, Colon, F.Eq, Sp, value, Quad, TextWord("in"), Sp, body);
    private static Formula TextWord(string word) => Seq(F.Text, Grp(F.Id(word)));
    private static Formula BigOperator(Formula op, Formula i, Formula domain, Formula value) =>
        Seq(op, Underscore, Grp(Seq(i, InMacro, Sp, domain)), Sp, value);
    private static Formula Primes(Formula m) => Call("Nat.primeFactors", m);
    private static Formula PrimeIndex(Formula m) =>
        new Formula.SetBuilder(Typed(F.Id("q"), Reg("N")), F.Id("q"), Primes(m));
    private static Formula Subsets(Formula m) => Call("Finset.erase",
        Call("Finset.powerset", Cast(Qualified("Finset.univ"), Call("Finset", PrimeIndex(m)))), Emptyset);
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
    private static Formula Squarefree(Formula body) =>
        Modulus(All("hm", Call("Squarefree", F.Id("m")), body));
    private static Formula WithFiniteResidues(Formula m, Formula body) =>
        Seq(TextWord("letI"), Sp, Call("NeZero", m), Sp, Colon, F.Eq, Sp,
            Langle, App(Seq(Operatorname, Grp(Qualified("Squarefree.ne"), Underscore, Grp(F.Id("zero")))), F.Id("hm")), Rangle, Quad, TextWord("in"), Sp, body);
    private static Formula SelectedPrimes(Formula s) =>
        BigOperator(Prod, F.Id("p"), s, Cast(F.Id("p"), Reg("N")));
    private static Formula SelectedPredecessors(Formula s) =>
        BigOperator(Prod, F.Id("p"), s, Cast(Sub(Cast(F.Id("p"), Reg("N")), D(1)), Reg("N")));

    private static Formula Crt()
    {
        Formula m = F.Id("m"), p = F.Id("p"), hm = F.Id("hm");
        var product = BigOperator(Prod, p, PrimeIndex(m), Zmod(Cast(p, Reg("N"))));
        return Disp(Squarefree(Typed(Call("squarefreeCRT", hm),
            Call("RingEquiv", Zmod(m), product))));
    }

    private static Formula Moment()
    {
        Formula m = F.Id("m"), a = F.Id("a"), pi = F.Id("pi"), s = F.Id("S");
        Formula p = F.Id("p"), x = F.Id("x"), c = F.Id("c"), mu = F.Id("mu");
        var real = Reg("R");
        var uniform = Div(Cast(SelectedPredecessors(s), real), Cast(SelectedPrimes(s), real));
        var point = App(Call("squarefreeCRT", F.Id("hm")), x);
        var coordinate = App(point, p);
        var condition = Seq(Forall, Sp, p, InMacro, Sp, s, Comma, Sp,
            Rel(coordinate, FormulaRelationOperator.NotEqual, D(0)));
        var indicator = Parenthesized(Seq(TextWord("if"), Sp, condition, Sp,
            TextWord("then"), Sp, D(1), Sp, TextWord("else"), Sp, D(0)));
        var mass = BigOperator(Sum, x, Zmod(m), Mul(App(pi, x), indicator));
        var equation = Eq(Mul(Sub(D(1), Mul(Sub(D(1), a), c)), mu), Mul(a, c));
        return Disp(Squarefree(All("a", real, All("pi", Arr(Zmod(m), real),
            Imp(Parenthesized(WithFiniteResidues(m, Call("Stationary", a, pi))),
                All("S", Call("Finset", PrimeIndex(m)),
                    WithFiniteResidues(m, Let(c, real, uniform, Let(mu, real, mass, equation)))))))));
    }

    private static Formula Clearing()
    {
        Formula r = F.Id("R"), a = F.Id("A"), f = F.Id("f"), d = F.Id("D"), n = F.Id("N");
        Formula t = F.Id("t"), p = F.Id("pi"), x = F.Id("x");
        var equation = Eq(Mul(Eval(f, t, d), App(p, x)), Eval(f, t, n));
        var range = And(Lt(D(0), t), Le(t, D(1)));
        var cleared = All("x", r, Ex("N", Poly(a), All("t", Reg("R"), All("pi", Arr(r, Reg("R")),
            Imp(And(range, Call("Stationary", t, p)), equation)))));
        var body = new Formula.Logic(Call("Clears", r, a, f, d), FormulaLogicOperator.Iff, cleared);
        return Disp(All("R", Seq(F.Id("Type"), Star), All("A", Seq(F.Id("Type"), Star), Seq(
            OpenBracket, Call("CommRing", r), CloseBracket, Sp,
            OpenBracket, Call("Fintype", r), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", r), CloseBracket, Sp,
            OpenBracket, Call("CommRing", a), CloseBracket, Sp,
            All("f", Call("RingHom", a, Reg("R")), All("D", Poly(a), body))))));
    }

    private static Formula FactorDefinitions(Formula m, Formula body)
    {
        Formula s = F.Id("S");
        var subsets = Call("Finset", PrimeIndex(m));
        var primeProduct = Let(Call("primeProduct", Cast(s, subsets)), Reg("N"), SelectedPrimes(s), body);
        return Let(Call("predecessorProduct", Cast(s, subsets)), Reg("N"), SelectedPredecessors(s), primeProduct);
    }

    private static Formula Rational()
    {
        Formula m = F.Id("m"), s = F.Id("S");
        var rational = Reg("Q");
        var root = Sub(D(1), Div(Cast(Call("primeProduct", s), rational),
            Cast(Call("predecessorProduct", s), rational)));
        var factor = Sub(F.Id("X"), Call("Polynomial.C", root));
        var product = BigOperator(Prod, s, Subsets(m), Parenthesized(factor));
        return Disp(Modulus(FactorDefinitions(m,
            Eq(Cast(Call("rationalDenominator", m), Poly(rational)), product))));
    }

    private static Formula Integral()
    {
        Formula m = F.Id("m"), s = F.Id("S");
        var integer = Reg("Z");
        var u = Cast(Call("predecessorProduct", s), integer);
        var l = Add(Call("Polynomial.C", Sub(Cast(Call("primeProduct", s), integer), u)),
            Mul(Call("Polynomial.C", u), F.Id("X")));
        var subset = Call("Finset", PrimeIndex(m));
        var top = Call("Polynomial.content", Call("linear", Cast(Qualified("Finset.univ"), subset)));
        var primitive = BigOperator(Prod, s, Call("nonemptySubsets", m),
            Call("Polynomial.primPart", Call("linear", s)));
        var result = Eq(Cast(Call("integralDenominator", m), Poly(integer)),
            Mul(Call("Polynomial.C", Call("topContent", m)), Call("primitiveProduct", m)));
        return Disp(Modulus(FactorDefinitions(m, Let(Call("linear", Cast(s, subset)), Poly(integer), l,
            Let(Call("nonemptySubsets", m), Call("Finset", subset), Subsets(m),
                Let(Call("topContent", m), integer, top,
                    Let(Call("primitiveProduct", m), Poly(integer), primitive, result)))))));
    }

    private static Formula Result()
    {
        Formula m = F.Id("m"), d = F.Id("D");
        var q = Call("rationalDenominator", m);
        var z = Call("integralDenominator", m);
        Formula Over(string coefficients, string map, Formula polynomial) =>
            Call("Clears", Zmod(m), Reg(coefficients), Call(map, Reg("R")), polynomial);
        Formula RationalClears(Formula polynomial) => Over("Q", "Rat.castHom", polynomial);
        Formula IntegralClears(Formula polynomial) => Over("Z", "Int.castRingHom", polynomial);
        var result = And(Call("Polynomial.Monic", q),
            And(RationalClears(q), And(All("D", Poly(Reg("Q")), Imp(RationalClears(d), Dvd(q, d))),
                And(Lt(D(0), Call("Polynomial.leadingCoeff", z)),
                    And(IntegralClears(z), All("D", Poly(Reg("Z")), Imp(IntegralClears(d), Dvd(z, d))))))));
        return Disp(Squarefree(WithFiniteResidues(m, result)));
    }
}
