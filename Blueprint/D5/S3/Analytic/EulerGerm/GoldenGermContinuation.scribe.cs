using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.EulerGerm;

internal sealed class GoldenGermContinuationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The golden Euler germ has a unique meromorphic representative in normal form "
        + "on the open right half-plane.",
        H("Meromorphic continuation of the golden Euler germ"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mode-weight"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/EulerGerm/GoldenGermContinuation.modeWeight"),
                H("Weight of a correction mode"),
                StatementSource.FromAuthor(Weight()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let phi be the golden ratio and beta(v) = floor((v+1)phi) - 1 - v(1-phi). "
                    + "E(M,N) consists of vectors of M natural numbers with total degree from one "
                    + "to N inclusive. Coordinates start at zero. Since beta(j+1) is at least "
                    + "phi squared plus j, every weight is at least phi squared."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("golden-germ-factorization"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/EulerGerm/GoldenGermContinuation.golden_germ_factorization"),
                H("Restoration by a finite product of signed zeta powers"),
                StatementSource.FromAuthor(Factorization()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write H(a) for Re(s) > a. The local factor L(p,s) sums p^(-s beta(v)) "
                        + "over natural v starting at zero. G(s) is the product of L(p,s) over "
                        + "all primes p. For a mode u the monomial evaluated at the prime p "
                        + "equals p^(-s weight(u)), by addition of the exponents. "
                        + "K(M,N,c,p,s) multiplies L(p,s) by the product of "
                        + "(1-p^(-s weight(u)))^c(u) over E(M,N).")),
                    Paragraph(Text(
                        "On H(1/phi^2) each scaled argument has real part greater than one. "
                        + "The Euler product for zeta has a nonzero limit there, so inversion "
                        + "and every integer power commute with the limit over finite prime sets. "
                        + "Multiplying these limits into the convergent product for G gives "
                        + "the product of K. Only the finite zeta product is cancelled. "
                        + "The identity includes empty mode sets and permits zeros of G."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("golden-germ-continuation"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/EulerGerm/GoldenGermContinuation.golden_germ_continuation"),
                H("Existence and uniqueness on the right half-plane"),
                StatementSource.FromAuthor(Continuation()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Meromorphic and Normal denote meromorphy and meromorphy in normal "
                        + "form on the indicated open set. Normal form takes the analytic "
                        + "extension value at removable singularities and zero at poles.")),
                    Paragraph(Text(
                        "Given e > 0 choose M and N so that e beta(M+1) and (N+1)e phi^2 "
                        + "are both at least two. Finite Euler cancellation supplies integers c "
                        + "for which K differs from one by at most C/p^2 on H(e), with an "
                        + "analytic product there. Every signed zeta power is meromorphic "
                        + "on the plane since (s-1) zeta(s) extends to an entire function. "
                        + "Normalize the product of the two parts on H(e). On the original "
                        + "domain it agrees with G, which is analytic there.")),
                    Paragraph(Text(
                        "Two such representatives coincide on H(max(e,f)) by the identity "
                        + "principle applied from H(max(e,f,1/phi^2)). At s in H(0) take "
                        + "e = Re(s)/2. The resulting function agrees locally with a single "
                        + "representative and therefore has normal form. The same identity "
                        + "principle gives uniqueness on H(0). Values outside H(0) are free. "
                        + "This argument does not locate the zeros."))),
                DescribeRole.Theorem))));

    private static Formula Weight()
    {
        Formula m = FormulaDsl.Id("M"), n = FormulaDsl.Id("N");
        Formula u = FormulaDsl.Id("u"), j = FormulaDsl.Id("j");
        return Disp(Seq(All(m, Num("N")), All(n, Num("N")), All(u, Call("E", m, n)),
            Call("weight", u), Eq, Sum, Underscore, Grp(D(0), Leq, Sp, j, Lt, m),
            Call("u", j), Call("beta", Seq(j, Plus, D(1)))));
    }

    private static Formula Original() =>
        Call("H", new Formula.Fraction(D(1), new Formula.Power(Varphi, D(2))));

    private static Formula Factorization()
    {
        Formula m = FormulaDsl.Id("M"), n = FormulaDsl.Id("N");
        Formula c = FormulaDsl.Id("c"), s = FormulaDsl.Id("s");
        Formula u = FormulaDsl.Id("u"), p = FormulaDsl.Id("p"), modes = Call("E", m, n);
        Formula primes = Grp(p, InMacro, Sp, Operatorname, Grp(FormulaDsl.Id("Primes")));
        return Disp(new Formula.Aligned([
            Seq(All(m, Num("N")), All(n, Num("N")), Forall, Sp, c, Colon, modes, To, Sp, Num("Z"),
                Comma, Sp, All(s, Original())),
            Seq(Call("G", s), Eq, Open, Prod, Underscore, Grp(u, InMacro, Sp, modes),
                new Formula.Power(Call("zeta", Seq(Call("weight", u), s)), Call("c", u)), Close,
                Sp, Times, Sp, Prod, Underscore, primes,
                Call("K", m, n, c, p, s))
        ]));
    }

    private static Formula Continuation()
    {
        Formula z = FormulaDsl.Id("Z"), w = FormulaDsl.Id("W");
        Formula s = FormulaDsl.Id("s"), h = Call("H", D(0));
        Formula agree(string name) =>
            Seq(Open, All(s, Original()), Call(name, s), Eq, Call("G", s), Close);
        return Disp(new Formula.Aligned([
            Seq(Exists, Sp, z, Colon, Num("C"), To, Sp, Num("C"), Comma, Sp,
                Call("Meromorphic", z, h), Sp, Land, Sp, Call("Normal", z, h), Sp, Land),
            Seq(agree("Z"), Sp, Land),
            Seq(Open, Forall, Sp, w, Colon, Num("C"), To, Sp, Num("C"), Comma, Sp,
                Call("Normal", w, h), Sp, Implies, Sp, agree("W"), Sp, Implies),
            Seq(All(s, h), Call("W", s), Eq, Call("Z", s), Close)
        ]));
    }

    private static Formula All(Formula x, Formula domain) =>
        Seq(Forall, Sp, x, InMacro, Sp, domain, Comma, Sp);
    private static Formula Num(string x) => Seq(Mathbb, Grp(FormulaDsl.Id(x)));
    private static Formula Call(string name, params Formula[] xs)
    {
        var pieces = new List<Formula> { Operatorname, Grp(FormulaDsl.Id(name)), Open };
        for (int i = 0; i < xs.Length; i++)
        {
            if (i != 0) pieces.Add(Comma);
            pieces.Add(xs[i]);
        }
        pieces.Add(Close);
        return Seq(pieces.ToArray());
    }
}
