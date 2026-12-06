using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Separator;

internal sealed class WeightedTranslationSchurDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/Separator/WeightedTranslationSchur.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A two-direction weighted row bounds complex translation correlations and the native Weil prime form.",
        H("Weighted finite translations"),
        Blocks(
            Paragraph(Text("Write M(f)=integral over the real line of normSq(f(x)), and "
                + "C(f,t)=integral over the real line of f(x) conjugate(f(x-t)), with Lebesgue measure. "
                + "The real weight w is measurable and nonnegative everywhere, and is strictly "
                + "positive wherever f is nonzero. Ratios use the usual totalized real division; "
                + "a zero denominator is multiplied by zero source mass.")),
            Describe.Lean(
                DescribeId.Create("finite-complex-translation-schur-bound"),
                DeclarationHandle.Create(Prefix + "finite_translation_schur"),
                H("The scalar ground-state estimate"),
                StatementSource.FromAuthor(TranslationStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The index type is arbitrary and the index set is finite. "
                    + "Shifts can be zero, signed or repeated. Only the coefficients in the set "
                    + "must be nonnegative. No sign assumption on R is needed. For two nonzero "
                    + "source values u,v and positive weights a,b, the difference between "
                    + "(b/a) normSq(u)+(a/b) normSq(v) and 2 Re(u conjugate(v)) equals "
                    + "normSq(bu-av)/(ab). If either source value vanishes the inequality follows "
                    + "from nonnegativity. Each directional weighted source density is bounded "
                    + "by R normSq(f), which supplies integrability without boundedness of w. "
                    + "The reverse density at x is the positive-direction density at x-d, so "
                    + "translation invariance retains both directions before applying the row bound. "
                    + "This is the scalar Schur method specialized to finitely many translations; "
                    + "no new general Schur principle or literature novelty is asserted."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-localized-prime-weighted-row-bound"),
                DeclarationHandle.Create(Prefix + "prime_term_le_weighted_row"),
                H("The original prime functional"),
                StatementSource.FromAuthor(PrimeStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Here A(N)=dyadicAddresses(N), S(N,e)=nCellSupport(N,e), "
                    + "and a(n)=vonMangoldt(n) times n to the power -1/2. The width condition "
                    + "uses natural subtraction N-1. Arithmetic localization reduces the original "
                    + "primeTerm(convolutionSquare(f)) to A(N). Each original summand keeps both "
                    + "samples at log(n) and -log(n); evenness of the convolution square gives "
                    + "exactly 2 a(n) Re C(f,log(n)). The preceding estimate therefore applies "
                    + "with its original arithmetic factors. No RH theorem is used. The weight-row "
                    + "hypothesis is retained: the explicit five-cell 719/480 ceiling and complete "
                    + "Weil positivity require further estimates. The original Gamma form and both "
                    + "pole contributions are outside this prime-term inequality."))),
                DescribeRole.Theorem)),
        []));

    private static Formula TranslationStatement()
    {
        Formula i = F.Id("i"), x = F.Id("x"), s = F.Id("s"), d = F.Id("d"), a = F.Id("a");
        Formula f = F.Id("f"), w = F.Id("w"), r = F.Id("R");
        Formula positiveCoefficients = ForAll([Bound("i", F.Id("I"))],
            Implies(Member(i, s), Le(D(0), Apply(a, i))));
        Formula row = SumOver("i", s, Multiply(Apply(a, i), Ratio(w, x, Apply(d, i))));
        Formula rowBound = ForAll([Bound("x", F.Id("Real"))],
            Implies(Ne(Apply(f, x), D(0)), Le(row, r)));
        Formula pairing = SumOver("i", s,
            Multiply(Apply(a, i), Call("Re", Call("C", f, Apply(d, i)))));
        return Disp(ForAll([Bound("I", Call("Type")), Bound("s", Call("Finset", F.Id("I"))),
            Bound("d", new Formula.TypeArrow(F.Id("I"), F.Id("Real"))),
            Bound("a", new Formula.TypeArrow(F.Id("I"), F.Id("Real"))),
            Bound("f", new Formula.TypeArrow(F.Id("Real"), F.Id("Complex"))),
            Bound("w", new Formula.TypeArrow(F.Id("Real"), F.Id("Real"))), Bound("R", F.Id("Real"))],
            Implies(All(positiveCoefficients, Call("Continuous", f), Call("HasCompactSupport", f),
                Weight(f, w), rowBound), Le(Multiply(D(2), pairing), Multiply(r, Call("M", f))))));
    }

    private static Formula PrimeStatement()
    {
        Formula f = F.Id("f"), n = F.Id("N"), e = F.Id("e"), w = F.Id("w"), r = F.Id("R");
        Formula x = F.Id("x"), k = F.Id("n");
        Formula row = SumOver("n", Call("dyadicAddresses", n),
            Multiply(Call("a", k), Ratio(w, x, Call("log", k))));
        Formula rowBound = ForAll([Bound("x", F.Id("Real"))],
            Implies(Ne(Apply(f, x), D(0)), Le(row, r)));
        Formula width = Lt(Multiply(D(2), e), new Formula.Fraction(D(1),
            Add(new Formula.Power(D(2), Subtract(n, D(1))), D(1))));
        Formula support = new Formula.Relation(Call("tsupport", f), FormulaRelationOperator.SubsetOf,
            Call("nCellSupport", n, e));
        return Disp(ForAll([Bound("f", F.Id("WeilTestFunction")), Bound("N", F.Id("Nat")),
            Bound("e", F.Id("Real")), Bound("w", new Formula.TypeArrow(F.Id("Real"), F.Id("Real"))),
            Bound("R", F.Id("Real"))], Implies(All(width, support, Weight(f, w), rowBound),
                Le(Call("Re", Call("primeTerm", Call("convolutionSquare", f))), Multiply(r, Call("M", f))))));
    }

    private static Formula Weight(Formula f, Formula w)
    {
        Formula x = F.Id("x");
        return All(Call("Measurable", w), ForAll([Bound("x", F.Id("Real"))],
            All(Le(D(0), Apply(w, x)), Implies(Ne(Apply(f, x), D(0)), Lt(D(0), Apply(w, x))))));
    }
    private static Formula Ratio(Formula w, Formula x, Formula d) =>
        new Formula.Fraction(Add(Apply(w, Subtract(x, d)), Apply(w, Add(x, d))), Apply(w, x));
    private static Formula SumOver(string name, Formula s, Formula body) =>
        Seq(Sum, Underscore, Grp(Member(F.Id(name), s)), Sp, Grp(body));
    private static Formula ForAll(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);
    private static Formula.BoundVariable Bound(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
    private static Formula Apply(Formula f, Formula x) => new Formula.Apply(f, [x]);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula Member(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula All(params Formula[] clauses)
    {
        Formula result = clauses[^1];
        for (int i = clauses.Length - 2; i >= 0; --i)
            result = new Formula.Logic(clauses[i], FormulaLogicOperator.And, result);
        return result;
    }
}
