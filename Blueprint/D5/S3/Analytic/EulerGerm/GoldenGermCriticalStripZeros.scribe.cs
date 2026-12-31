using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.EulerGerm;

internal sealed class GoldenGermCriticalStripZerosDocument : IScribeDocumentDefinition
{
    private const string Path = "D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two zeta factors and two small primes detect all nonreal zeros on the closed "
        + "critical half-plane of the golden Euler germ.",
        H("Zeros and real orders of the golden Euler germ"),
        Blocks(
            Paragraph(Text(
                "Write a = phi^2, b = phi^3, D = 2a and h = 1/phi^4. Here phi is the golden "
                + "ratio and H(t) is the open half-plane Re(s) > t. The local factor L(p,s) "
                + "is the sum of p^(-s beta(v)) for v starting at zero, with "
                + "beta(v) = floor((v+1)phi) - 1 - v(1-phi). G is the prime product of L.")),
            Paragraph(Text(
                "E(M,N) consists of M natural coordinates, starting at index zero, of total "
                + "degree between one and N inclusive. A mode u has weight w(u) equal to "
                + "the sum of u(j) beta(j+1). Multiply each L by the finite product of "
                + "(1-p^(-s w(u)))^c(u) over E to obtain K. Write P(M,N,c,s) for the prime "
                + "product of K and Abs(M,N,c,s) for summability of |K-1| over the primes P.")),
            Describe.Lean(
                DescribeId.Create("corrected-zero"),
                DeclarationHandle.Create(Path + "golden_corrected_product_zero_iff"),
                H("Detection by a local zero"),
                StatementSource.FromAuthor(Test()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A zero local factor kills the product. Conversely, if every local sum "
                    + "is nonzero, even the one at two must converge. Its terms can tend to "
                    + "zero only for positive real part. There every monomial has modulus "
                    + "below one, so each signed correction is nonzero. Absolute summability "
                    + "then excludes a zero limit. Integer powers alone give no such bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("closed-cut"),
                DeclarationHandle.Create(Path + "golden_corrected_closed"),
                H("The certified product includes the cutoff"),
                StatementSource.FromAuthor(Boundary()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For fixed M and N one choice of coefficients works uniformly "
                    + "for all admissible cutoffs. Take Re(s) as the cutoff. It is positive by "
                    + "the second inequality. For each p, continuity extends the same bound "
                    + "C/p^2 on |K-1| to the boundary. The majorant sums over all primes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("real-factors"),
                DeclarationHandle.Create(Path + "golden_real_factors"),
                H("Strict real lower bound"),
                StatementSource.FromAuthor(Positive()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The constant term contributes one. The convergent real tail has positive "
                    + "terms, including the first excited mode. The local zero criterion "
                    + "therefore rules out any zero of a corrected product satisfying Abs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("local-zeros"),
                DeclarationHandle.Create(Path + "golden_local_zeros"),
                H("Only two primes remain"),
                StatementSource.FromAuthor(Local()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For p at least five the critical-line estimate bounds the norm sum of "
                    + "the excited modes strictly below one. Each majorant decreases as the "
                    + "real part increases. Primality leaves two and three as the only cases."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("modes"),
                DeclarationHandle.Create(Path + "golden_cancellation_modes"),
                H("Signs and exact low weights"),
                StatementSource.FromAuthor(Modes()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write R for the polynomial (1 + sum Xj) times the product of "
                        + "(1-X^u)^max(c(u),0), minus the product with c replaced by -c. "
                        + "Low(M,N,c) requires zero coefficients in R for each Xj when "
                        + "N is at least one and for X0^2 when M is positive and N is at "
                        + "least two. Write e(j) for the unit vector and A(j) for a at "
                        + "zero and b elsewhere.")),
                    Paragraph(Text(
                        "For a polynomial with constant one record its pure linear and "
                        + "quadratic coefficients as -x and x(x-1)/2 - y. Multiplication "
                        + "adds the pairs (x,y). The linear polynomial contributes (-1,1), "
                        + "forcing c(e(j)) = 1 and c(2e(0)) = -1 when these modes occur. "
                        + "The weight is at least a times the degree plus the sum of j u(j). "
                        + "At degree two equality with D forces support at zero. At degree "
                        + "one use beta(1) = a, beta(2) = b and beta(3) = phi^4 > D, "
                        + "followed by strictly positive gaps."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Agreement means Z equals G throughout H(1/a). Normal and Meromorphic refer "
                + "to H(h), with Normal requiring meromorphic normal form. The unique normal "
                + "continuation on H(0) satisfies both by restriction. The second-order "
                + "factorization on H(1/a) compares Z to zeta(as) zeta(bs) times the inverse "
                + "of zeta(Ds) times the analytic remainder. The identity theorem for normal "
                + "representatives gives equality on punctured neighborhoods throughout H(h).")),
            Describe.Lean(
                DescribeId.Create("critical-zeros"),
                DeclarationHandle.Create(Path + "golden_germ_critical_halfplane_zeros"),
                H("Analyticity, zero classification and realization"),
                StatementSource.FromAuthor(Strip()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "On H(h) the second-order remainder has local factors "
                        + "(1-p^(-bs)) L(p,s)/(1+p^(-as)). Its zero criterion identifies "
                        + "a zero of the remainder with a zero of some L(p,s). For Re(s) "
                        + "at least 1/D only the primes two and three can contribute.")),
                    Paragraph(Text(
                        "Away from the real axis none of the three arguments is one. "
                        + "Re(Ds) is at least one, so the denominator is nonzero by the "
                        + "unconditional zeta theorem including the boundary. Normal form "
                        + "restores the analytic value. A zeta zero of real part at least "
                        + "one half is nonreal by positive-real nonvanishing, and division "
                        + "by a realizes it. Analytic(Z,s) denotes complex analyticity at s. "
                        + "The alternatives may overlap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("real-orders"),
                DeclarationHandle.Create(Path + "golden_germ_real_axis_singularities"),
                H("The complete real divisor above h"),
                StatementSource.FromAuthor(Orders()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Order denotes meromorphic order, so negative one means a simple pole. "
                    + "At one the completed product (s-1) zeta(s) has value one. A nonzero "
                    + "linear scaling preserves order. Each positive real argument away "
                    + "from one contributes order zero, as does the remainder by local "
                    + "positivity. The three distinct scalings therefore give two simple "
                    + "poles and a simple zero. Punctured equality suffices for all orders."))),
                DescribeRole.Theorem))));

    private static Formula M => F.Id("M");
    private static Formula N => F.Id("N");
    private static Formula C => F.Id("c");
    private static Formula S => F.Id("s");
    private static Formula A => F.Id("a");
    private static Formula B => F.Id("b");
    private static Formula Twice => F.Id("D");
    private static Formula Cut => new Formula.Fraction(D(1), Twice);
    private static Formula Size() => Seq(All(M, Num("N")), All(N, Num("N")));
    private static Formula Powers(Formula quantifier) =>
        Seq(quantifier, Sp, C, Colon, Call("E", M, N), To, Sp, Num("Z"), Comma, Sp);
    private static Formula AbsAt(Formula s) => Call("Abs", M, N, C, s);
    private static Formula Product(Formula s) => Call("P", M, N, C, s);
    private static Formula LocalZero(Formula p) => Seq(Call("L", p, S), Eq, D(0));
    private static Formula Small() => Seq(LocalZero(D(2)), Sp, Lor, Sp, LocalZero(D(3)));
    private static Formula AnyPrime() =>
        Seq(Exists, Sp, F.Id("p"), InMacro, Sp, Num("P"), Comma, Sp, LocalZero(F.Id("p")));
    private static Formula Detection() => Seq(Product(S), Eq, D(0), Sp, Iff, Sp, AnyPrime());

    private static Formula Test() => Disp(new Formula.Aligned([
        Seq(Size(), Powers(Forall), All(S, Num("C")), AbsAt(S), Sp, Implies),
        Detection()
    ]));

    private static Formula Boundary() => Disp(new Formula.Aligned([
        Seq(Size(), Powers(Exists), All(S, Num("C"))),
        Seq(D(2), Leq, Sp, Call("Re", S), Call("beta", Seq(M, Plus, D(1))), Sp, Land, Sp,
            D(2), Leq, Sp, Open, N, Plus, D(1), Close, Call("Re", S), A, Sp, Implies),
        Seq(AbsAt(S), Sp, Land, Sp, Open, Detection(), Close)
    ]));

    private static Formula Positive()
    {
        Formula r = F.Id("r"), p = F.Id("p");
        return Disp(new Formula.Aligned([
            Seq(All(r, Num("R")), D(0), Lt, r, Sp, Implies, Sp,
                Open, All(p, Num("P")), D(1), Lt, Call("Re", Call("L", p, r)), Close, Sp, Land),
            Seq(Open, Size(), Powers(Forall), AbsAt(r), Sp, Implies, Sp,
                Product(r), Neq, Sp, D(0), Close)
        ]));
    }

    private static Formula Local() => Disp(new Formula.Aligned([
        Seq(All(S, Num("C")), Cut, Leq, Sp, Call("Re", S), Sp, Implies),
        Seq(Open, AnyPrime(), Close, Sp, Iff, Sp, Open, Small(), Close)
    ]));

    private static Formula Modes()
    {
        Formula u = F.Id("u"), j = F.Id("j"), w = Call("w", u), c = Call("c", u);
        return Disp(new Formula.Aligned([
            Seq(Size(), Powers(Forall), Call("Low", M, N, C), Sp, Implies, Sp,
                All(u, Call("E", M, N))),
            Seq(Open, Call("deg", u), Eq, D(1), Sp, Implies, Sp, c, Eq, D(1), Close, Sp, Land),
            Seq(Open, c, Lt, D(0), Sp, Implies, Sp, D(2), Leq, Sp, Call("deg", u), Sp,
                Land, Sp, Twice, Leq, Sp, w, Close, Sp, Land),
            Seq(Open, w, Leq, Sp, Twice, Sp, Iff, Sp, Exists, Sp, j, InMacro, Sp,
                Call("Fin", M), Comma),
            Seq(Open, u, Eq, Call("e", j), Sp, Land, Sp, j, Leq, Sp, D(1), Sp, Land, Sp,
                c, Eq, D(1), Sp, Land, Sp, w, Eq, Call("A", j), Close, Sp, Lor),
            Seq(Open, u, Eq, D(2), Call("e", j), Sp, Land, Sp, j, Eq, D(0), Sp, Land, Sp,
                c, Eq, Minus, D(1), Sp, Land, Sp, w, Eq, Twice, Close, Close)
        ]));
    }

    private static Formula Hypothesis(string regularity) =>
        Seq(Forall, Sp, F.Id("Z"), Colon, Num("C"), To, Sp, Num("C"), Comma, Sp,
            Call(regularity, F.Id("Z")), Sp, Land, Sp, Call("Agreement", F.Id("Z")),
            Sp, Implies);

    private static Formula Strip()
    {
        Formula r = F.Id("r"), t = new Formula.Fraction(r, A);
        return Disp(new Formula.Aligned([
            Hypothesis("Normal"),
            Seq(Open, All(S, Num("C")), Cut, Leq, Sp, Call("Re", S), Sp, Land, Sp,
                Call("Im", S), Neq, Sp, D(0), Sp, Implies),
            Seq(Call("Analytic", F.Id("Z"), S), Sp, Land, Sp, Open,
                Call("Z", S), Eq, D(0), Sp, Iff),
            Seq(Call("zeta", Seq(A, S)), Eq, D(0), Sp, Lor, Sp,
                Call("zeta", Seq(B, S)), Eq, D(0), Sp, Lor, Sp, Small(), Close, Close, Sp, Land),
            Seq(Open, All(r, Num("C")), Call("zeta", r), Eq, D(0), Sp, Land, Sp,
                new Formula.Fraction(D(1), D(2)), Leq, Sp, Call("Re", r), Sp, Implies),
            Seq(Call("Analytic", F.Id("Z"), t), Sp, Land, Sp, Call("Z", t), Eq, D(0), Close)
        ]));
    }

    private static Formula Orders()
    {
        Formula r = F.Id("r"), x = new Formula.Fraction(D(1), A);
        Formula y = new Formula.Fraction(D(1), B);
        Formula Order(Formula s) => Call("Order", F.Id("Z"), s);
        return Disp(new Formula.Aligned([
            Hypothesis("Meromorphic"),
            Seq(Order(x), Eq, Minus, D(1), Sp, Land, Sp, Order(y), Eq, Minus, D(1), Sp,
                Land, Sp, Order(Cut), Eq, D(1), Sp, Land),
            Seq(Open, All(r, Num("R")), F.Id("h"), Lt, r, Sp, Land, Sp, r, Neq, Sp, x, Sp,
                Land, Sp, r, Neq, Sp, y, Sp, Land, Sp, r, Neq, Sp, Cut, Sp, Implies),
            Seq(Order(r), Eq, D(0), Close)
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
