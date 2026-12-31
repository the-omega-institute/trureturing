using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.EulerGerm;

internal sealed class GoldenCorrectedProductDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The infinite golden tail and the finite Euler corrections admit uniform prime bounds.",
        H("Analytic corrected products of the golden germ"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("golden-tail-uniform"),
                DeclarationHandle.Create("D5/S3/Analytic/EulerGerm/GoldenCorrectedProduct.golden_tail_uniform"),
                H("Truncation at an arbitrary golden mode"),
                StatementSource.FromAuthor(Tail()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let phi be the golden ratio and beta(v) = floor((v+1)phi) - 1 - v(1-phi). "
                        + "For a natural prime p, L(p,s) sums p^(-s beta(v)) over v >= 0. "
                        + "R(M,p,s) sums precisely the terms v = k + M + 1 for k >= 0. "
                        + "Write S(M,p,s) for the finite sum of z(j) = exp(-beta(j+1)s log p) "
                        + "over 0 <= j < M. The initial term of L is one because beta(0) = 0.")),
                    Paragraph(Text(
                        "Put q(e) = 2^(-e phi). The first omitted exponent is beta(M+1). "
                        + "H(e) is the open half-plane Re(s) > e. Analytic means complex analytic "
                        + "at every point of the indicated set. The estimate includes Re(s) = e.")),
                    Paragraph(Text(
                        "Each consecutive difference of beta is either phi or phi squared. "
                        + "Summing k such gaps gives beta(k+M+1) >= beta(M+1) + k phi. "
                        + "For Re(s) >= e > 0 the kth tail term therefore has modulus at most "
                        + "p^(-e beta(M+1)) q(e)^k. Summation gives the first inequality. "
                        + "When e beta(M+1) >= 2 the leading power is at most 1/p^2. "
                        + "Absolute convergence justifies the split, so the tail on H(0) equals "
                        + "the analytic local factor minus an entire finite sum and the constant one. "
                        + "At s = 0 every summand is one and the series diverges."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("golden-corrected-product"),
                DeclarationHandle.Create("D5/S3/Analytic/EulerGerm/GoldenCorrectedProduct.golden_corrected_product"),
                H("Signed corrections and their analytic prime product"),
                StatementSource.FromAuthor(Product()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "E(M,N) consists of vectors u of M natural numbers with total degree "
                        + "between one and N inclusive. For c indexed by E(M,N), K(M,N,c,p,s) "
                        + "is L(p,s) multiplied by the product over u of (1-z^u)^c(u), where "
                        + "z^u is the product of z(j)^u(j). P(M,N,c,s) is the product of K over "
                        + "all primes. Omitted final arguments denote functions of those arguments.")),
                    Paragraph(Text(
                        "LocalProduct(K,P,H) means that products over finite sets of primes, "
                        + "directed by inclusion, converge locally uniformly to P on H. "
                        + "The integers c are chosen before e. The degree cutoff forces e > 0. "
                        + "Both cutoffs allow equality, and either index set may be empty.")),
                    Paragraph(Text(
                        "Apply finite integer Euler cancellation to one plus the sum of the M "
                        + "coordinates with all linear coefficients one. After clearing denominators, "
                        + "the polynomial error has total degree at least N+1 in each of its terms. "
                        + "Each coordinate has weight at least phi squared. Thus the least possible "
                        + "weight allowed by degree alone is (N+1) phi squared when M > 0, attained "
                        + "by z(0)^(N+1) since beta(1) = phi squared. The condition (N+1)e phi^2 >= 2 "
                        + "is exactly what forces inverse-square decay from this information alone. "
                        + "For an empty set of coordinates or a polynomial in which the lightest "
                        + "terms cancel, a weaker condition may suffice. Exploiting such cancellations "
                        + "requires tracking the weights of the surviving terms.")),
                    Paragraph(Text(
                        "The tail estimate supplies an analytic perturbation with constant "
                        + "1/(1-q(e)). The corrected deviation is bounded by C/p^2 uniformly in "
                        + "p and s. At p = 2 and s = e+1 this bound already implies C >= 0. "
                        + "Summability of the inverse prime "
                        + "squares gives local uniform convergence, and the holomorphic finite "
                        + "products have a holomorphic limit.")),
                    Paragraph(Text(
                        "For any fixed e > 0 both left sides of the cutoffs grow without bound "
                        + "as their respective orders grow. The product may have zeros. Recovering "
                        + "a meromorphic continuation of the original germ also requires restoring "
                        + "the zeta factors and comparing representatives on overlaps."))),
                DescribeRole.Theorem))));

    private static Formula Tail()
    {
        Formula m = FormulaDsl.Id("M"), p = FormulaDsl.Id("p"), e = FormulaDsl.Id("e"), s = FormulaDsl.Id("s");
        Formula r = Call("R", m, p, s), d = Par(D(1), Minus, Call("q", e));
        return Disp(new Formula.Aligned([
            Seq(All(m, Num("N")), All(p, Seq(Operatorname, Grp(FormulaDsl.Id("Primes"))))),
            Seq(Open, All(s, Num("C")), D(0), Lt, Call("Re", s), Sp, Implies, Sp,
                Call("L", p, s), Eq, D(1), Plus, Call("S", m, p, s), Plus, r, Close, Sp, Land),
            Seq(Call("Analytic", Call("R", m, p), Call("H", D(0))), Sp, Land),
            Seq(All(e, Num("R")), D(0), Lt, e, Sp, Implies, Sp,
                All(s, Num("C")), e, Leq, Sp, Call("Re", s), Sp, Implies),
            Seq(Call("norm", r), Leq, Sp, new Formula.Fraction(
                new Formula.Power(p, Seq(Minus, e, Call("beta", Seq(m, Plus, D(1))))), d), Sp, Land),
            Seq(Open, D(2), Leq, Sp, e, Call("beta", Seq(m, Plus, D(1))), Sp, Implies, Sp,
                Call("norm", r), Leq, Sp, new Formula.Fraction(D(1),
                    Seq(d, new Formula.Power(p, D(2)))), Close)
        ]));
    }

    private static Formula Product()
    {
        Formula m = FormulaDsl.Id("M"), n = FormulaDsl.Id("N"), p = FormulaDsl.Id("p"), e = FormulaDsl.Id("e"), s = FormulaDsl.Id("s");
        Formula c = FormulaDsl.Id("c"), cap = FormulaDsl.Id("C"), h = Call("H", e);
        Formula k = Call("K", m, n, c), g = Call("P", m, n, c);
        return Disp(new Formula.Aligned([
            Seq(All(m, Num("N")), All(n, Num("N")), Exists, Sp, c, Colon,
                Call("E", m, n), To, Sp, Num("Z"), Comma, Sp, All(e, Num("R"))),
            Seq(D(2), Leq, Sp, e, Call("beta", Seq(m, Plus, D(1))), Sp, Implies, Sp,
                D(2), Leq, Sp, Par(n, Plus, D(1)), e, new Formula.Power(Varphi, D(2)), Sp, Implies),
            Seq(Exists, Sp, cap, InMacro, Sp, Num("R"), Comma),
            Seq(Open, All(p, Seq(Operatorname, Grp(FormulaDsl.Id("Primes")))), Call("Analytic", Call("K", m, n, c, p), h), Sp, Land),
            Seq(Open, All(s, h), Call("norm", Seq(Call("K", m, n, c, p, s), Minus, D(1))),
                Leq, Sp, new Formula.Fraction(cap, new Formula.Power(p, D(2))), Close, Close, Sp, Land),
            Seq(Call("LocalProduct", k, g, h), Sp, Land, Sp, Call("Analytic", g, h))
        ]));
    }

    private static Formula All(Formula x, Formula domain) =>
        Seq(Forall, Sp, x, InMacro, Sp, domain, Comma, Sp);
    private static Formula Num(string x) => Seq(Mathbb, Grp(FormulaDsl.Id(x)));
    private static Formula Par(params Formula[] xs) => Seq(Open, Seq(xs), Close);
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
