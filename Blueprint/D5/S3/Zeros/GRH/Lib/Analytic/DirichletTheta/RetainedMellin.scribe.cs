using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.GRH.Lib.Analytic.DirichletTheta;

internal sealed class RetainedMellinDocument : IScribeDocumentDefinition
{
    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula IntegralAbove(Formula variable, Formula cutoff, Formula integrand) =>
        Seq(Int, Underscore, Grp(variable, Gt, cutoff), Sp, integrand, Thin, F.Id("d"), variable);

    private static Formula Statement()
    {
        var j = F.Id("j");
        var c = F.Id("c");
        var s = F.Id("s");
        var cutoffScale = F.Id("T");
        var p = F.Id("p");
        var n = F.Id("n");
        var cutoffIndex = F.Id("N");
        var u = F.Id("u");
        var t = F.Id("t");
        var a = F.Id("A");
        var integral = F.Id("I");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var complexes = Seq(Mathbb, Grp(F.Id("C")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var one = D(1);
        var zero = D(0);
        var exponent = Seq(s, Minus, one);
        var gap = Seq(p, Minus, Apply(Re, s));
        var term = Apply(a, n);
        var let = Seq(Operatorname, Grp(F.Id("let")));
        var gaussian = Apply(Seq(F.Id("g"), Underscore, Grp(j)), u);
        var theta = Apply(Seq(Theta, Underscore, Grp(j, Comma, c)), t);
        var retainedTerm = Seq(Apply(c, n), Sp, new Formula.Power(n, Seq(Minus, s)), Sp,
            IntegralAbove(u, new Formula.Fraction(n, cutoffScale),
                Seq(new Formula.Power(u, exponent), Sp, gaussian)));
        var retainedIntegral = IntegralAbove(t, new Formula.Power(cutoffScale, Seq(Minus, one)),
            Seq(new Formula.Power(t, exponent), Sp, theta));
        var positiveTermFamily = Seq(n, Colon, naturals, Underscore, Grp(F.Id("pos")),
            Sp, Mapsto, Sp, term);
        var finiteSum = Seq(Sum, Underscore, Grp(one, Leq, Sp, n, Leq, Sp, cutoffIndex), Sp, term);
        var error = new Formula.Norm(Seq(integral, Minus, finiteSum));
        var bound = new Formula.Fraction(
            Seq(D(3), Sp, new Formula.Power(p, p), Sp, new Formula.Power(cutoffScale, gap), Sp,
                new Formula.Power(cutoffIndex, Seq(one, Minus, p))),
            Seq(Open, gap, Close, Open, p, Minus, one, Close));

        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, j, Colon, Apply(Seq(Operatorname, Grp(F.Id("Fin"))), D(2)),
                Comma, Sp, c, Colon, naturals, To, Sp, complexes, Comma, Sp,
                s, Colon, complexes, Comma, Sp, cutoffScale, Comma, p, Colon, reals, Comma),
            Seq(Open, Forall, Sp, n, Colon, naturals, Comma, Sp,
                new Formula.Norm(Apply(c, n)), Leq, Sp, one, Close, Sp, Land, Sp,
                zero, Lt, cutoffScale, Sp, Land, Sp, one, Lt, p, Sp, Land, Sp,
                Apply(Re, s), Lt, p, Sp, Longrightarrow),
            Seq(let, Sp, term, Colon, Eq, retainedTerm, Comma),
            Seq(let, Sp, integral, Colon, Eq, retainedIntegral, Comma),
            Seq(Apply(Seq(Operatorname, Grp(F.Id("HasSum"))), positiveTermFamily, integral),
                Sp, Land, Sp),
            Seq(Open, Forall, Sp, cutoffIndex, Colon, naturals, Comma, Sp,
                one, Leq, Sp, cutoffIndex, Sp, Longrightarrow, Sp, error, Leq, Sp, bound, Close)
        ]));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Retained theta Mellin series", H("Retained Theta Mellin Series"),
        Blocks(Describe.Lean(
            DescribeId.Create("retained-mellin-series-and-tail"),
            DeclarationHandle.Create(
                "D5/S3/Zeros/GRH/Lib/Analytic/DirichletTheta/RetainedMellin.hasSum_retained_mellin_gaussianTheta_and_tail_bound"),
            H("Exact retained series and finite truncation bound"),
            StatementSource.FromAuthor(Statement()), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Here gⱼ(u) is gaussianMonomial j u, given by uʲ exp(−πu²). "
                    + "The theta function is gaussianTheta j c t, the sum of c(n) gⱼ(nt) "
                    + "over positive natural numbers. "
                    + "The integrals use real Lebesgue measure. The powers appearing in the integrands "
                    + "and n^(−s) are complex powers. The powers in the error bound are real.")),
                Paragraph(Text(
                    "The existing Gaussian estimate yields |gⱼ(u)| ≤ 3 p^p u^(−p) for u > 0. "
                    + "Integrating the weighted bound from 1/T gives a norm integral at most "
                    + "3 p^p T^(p−Re(s)) n^(−p)/(p−Re(s)) for the nth summand. "
                    + "This bound is summable because p > 1, which allows termwise integration. "
                    + "The substitution u = nt produces each term A(n).")),
                Paragraph(Text(
                    "Subtracting the finite sum leaves the terms with n > N. "
                    + "The norm of this tail is bounded by the same coefficient majorant, "
                    + "using the decreasing power integral ∫_N^∞ x^(−p) dx = N^(1−p)/(p−1). "
                    + "[Source derivation](https://github.com/the-omega-institute/"
                    + "trureturing-requests/issues/764#issuecomment-7252281321)"))),
            DescribeRole.Theorem))));
}
