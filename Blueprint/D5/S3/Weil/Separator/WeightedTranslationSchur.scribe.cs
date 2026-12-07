using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Separator;

internal sealed class WeightedTranslationSchurDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/Separator/WeightedTranslationSchur.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A two-direction weighted row bounds complex translations and supplies a localized prime application.",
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
            Paragraph(Text("For the original prime functional, let f be a WeilTestFunction, "
                + "N a natural number, e a real number, "
                + "and R real. Put A(N)=dyadicAddresses(N), S(N,e)=nCellSupport(N,e), and "
                + "a(n)=vonMangoldt(n) times n to the power -1/2. Assume "
                + "2e<1/(2^(N-1)+1), using natural subtraction N-1, and "
                + "tsupport(f) contained in S(N,e). Let w be measurable and nonnegative "
                + "everywhere, with w(x)>0 wherever f(x) is nonzero. If, at every such x, "
                + "the sum over n in A(N) of a(n)(w(x-log n)+w(x+log n))/w(x) is at most R, "
                + "then Re primeTerm(convolutionSquare(f)) is at most R M(f).")),
            Paragraph(Text("The arithmetic localization theorem "
                + "NCellPrimeLocalization.prime_term_eq_dyadic_addresses gives the exact finite "
                + "sum over A(N). Substitute s=A(N), d(n)=log n and alpha(n)=a(n) in the "
                + "translation estimate. The coefficients are nonnegative. Each original prime "
                + "summand retains the samples at log n and -log n. Evenness of the convolution "
                + "square makes its real part exactly 2 a(n) Re C(f,log n), including the "
                + "original Mangoldt and inverse-square-root factors. This gives the stated "
                + "inequality without RH or a common cell profile. The pointwise row bound "
                + "is the only additional analytic premise.")),
            Paragraph(Text("Take N=5 and 2e<1/17. Write I(j)={x : (j-2)log 2-e <= x and x <= (j-2)log 2+e} "
                + "for j=0,1,2,3,4, and assume tsupport(f) is contained in their union. "
                + "Set b=(100,168,251,336,400), B(x)=sum_j b(j) indicator(I(j),x), and "
                + "w(x)=exp(-x/2)B(x). The cells are disjoint because 2e<log 2. "
                + "For x in I(i) and integer k, translation by k log 2 belongs to I(j) exactly when j=i+k. "
                + "Hence B(x)=b(i)>0 wherever f(x) is nonzero, and the ground state is "
                + "measurable and nonnegative on the whole real line. This includes the "
                + "zero source and needs no positive lower bound on e.")),
            Paragraph(Text("For n>0, the product of n^(-1/2) with "
                + "(w(x-log n)+w(x+log n))/w(x) is exactly "
                + "(B(x-log n)+B(x+log n)/n)/B(x) when B(x) is nonzero. "
                + "The surviving addresses are 2,4,8,16 and each Mangoldt factor is log 2. "
                + "After division by log 2, the five rows are "
                + "171/80,719/336,536/251,719/336,171/80. Their maximum is 719/336. "
                + "The translation theorem therefore gives Re primeTerm(convolutionSquare(f)) "
                + "at most (log 2)(719/336)M(f), and log 2<7/10 gives the ceiling "
                + "(719/480)M(f). This lies M(f)/480 below (3/2)M(f); a strict gap "
                + "requires positive mass. Both translation directions and the native "
                + "factor of two are retained. No common cell profile or RH assumption "
                + "is used. The original Gamma and both pole contributions still require "
                + "separate estimates for complete Weil positivity."))),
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
