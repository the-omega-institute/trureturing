using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.EulerGerm;

internal sealed class GoldenBraggZeroAvoidanceDocument : IScribeDocumentDefinition
{
    private const string Path = "D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fibonacci frequencies align the phases of golden Euler factors. "
        + "The resulting zero-free intervals persist on closed right half-planes.",
        H("Fibonacci peaks and zeros of golden Euler factors"),
        Blocks(
            Paragraph(Text(
                "Write P for the primes, phi for the golden ratio and F for the Fibonacci "
                + "sequence starting at 0 and 1. Set beta(v) = floor((v+1)phi) - 1 - v(1-phi). "
                + "The sum of p^(-s beta(v)) over natural v starting at zero is L(p,s). "
                + "The variables x and t denote the real and imaginary parts of s.")),
            Describe.Lean(
                DescribeId.Create("frequency"),
                DeclarationHandle.Create(Path + "braggFreq"),
                H("Centers of the peaks"),
                StatementSource.FromAuthor(Disp(Seq(Prime, Harmonic, Index, Center, Eq,
                    new Formula.Fraction(Seq(D(2), Pi, Sp, M, Call("F", K)), LogP)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Multiplication by log p turns the center into a whole number of turns. "
                    + "A negative harmonic reflects the center across zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ratio"),
                DeclarationHandle.Create(Path + "braggRatio"),
                H("Geometric decay"),
                StatementSource.FromAuthor(Disp(Seq(Prime, RealX, Ratio, Eq,
                    new Formula.Power(P, Seq(Minus, X, Varphi))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The floor lies between v+1 and 2v+1 inclusive. Thus beta(v) lies between "
                    + "v phi and v phi squared. For x positive, the modulus of term v is "
                    + "at most r(p,x) to the power v."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("defect"),
                DeclarationHandle.Create(Path + "braggDefect"),
                H("Residual phase per index"),
                StatementSource.FromAuthor(Disp(Seq(Harmonic, Index, Defect, Eq,
                    D(2), Pi, Sp, AbsVal(M), new Formula.Power(Varphi, Seq(Minus, K))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Subtracting phi F(k) from F(k+1) gives (1-phi)^k. Since beta(v) differs "
                    + "from v phi by an integer, m F(k) beta(v) equals an integer minus "
                    + "m v (1-phi)^k. At the center the angle in the exponential therefore "
                    + "reduces to 2 pi m v (1-phi)^k modulo whole turns."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("bound"),
                DeclarationHandle.Create(Path + "braggBound"),
                H("Error at a displaced frequency"),
                StatementSource.FromAuthor(Disp(Seq(Prime, RealX, Harmonic, Index, RealT,
                    Bound(X, T), Eq, new Formula.Fraction(Ratio, SquareGap),
                    Open, Defect, Plus, Slope, Dist(T), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Moving from the center to t adds the angle "
                    + "-(t-c(p,m,k)) log(p) beta(v). Its magnitude is at most v times "
                    + "the second term in parentheses."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("radius"),
                DeclarationHandle.Create(Path + "braggRadius"),
                H("Signed radius at error one"),
                StatementSource.FromAuthor(Disp(Seq(Prime, RealX, Harmonic, Index, Radius(X),
                    Eq, new Formula.Fraction(Seq(new Formula.Fraction(SquareGap, Ratio),
                        Minus, Defect), Slope)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive x the bound B is at most one exactly when the distance to "
                    + "the center is at most R. A negative R gives an empty interval."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("deviation"),
                DeclarationHandle.Create(Path + "golden_bragg_deviation_bound"),
                H("Constructive interference"),
                StatementSource.FromAuthor(Disp(Seq(Prime, RealX, Harmonic, Index, RealT,
                    AbsVal(Seq(Local(Shift(T)), Minus, Local(X))), Leq, Sp, Bound(X, T)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The chord from one to a unit complex exponential has length at most "
                    + "the absolute angle. Apply this to the reduced phase and sum the "
                    + "majorant using the sum of v r^v, which is r/(1-r)^2 for 0 < r < 1. "
                    + "At the center the error is bounded by r/(1-r)^2 times the defect. "
                    + "For nonpositive x the series diverge and their assigned sums are "
                    + "both zero. At x = 0 division by zero also has value zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("windows"),
                DeclarationHandle.Create(Path + "golden_bragg_zero_avoidance"),
                H("Convergence, positive real parts and strict separation"),
                StatementSource.FromAuthor(Windows()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The defect tends to zero geometrically. The limiting real value exceeds "
                    + "one, so even the endpoints at error one have positive real part. "
                    + "As the real part increases, r decreases and (1-r)^2/r increases. "
                    + "A zero must therefore stay strictly outside the closed interval "
                    + "computed at the left edge of the half-plane."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("overlap"),
                DeclarationHandle.Create(Path + "golden_bragg_critical_zeros"),
                H("Two zeta tests under strict local bounds"),
                StatementSource.FromAuthor(Overlap()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write H(a) for the open half-plane Re(s) > a, NF for meromorphy in "
                    + "normal form and An for complex analyticity at a point. G is the "
                    + "product of L over all primes. Away from the real axis, only two "
                    + "local factors can add zeros to the two scaled zeta tests here. "
                    + "For each of 2 and 3, choose a harmonic and index that make B smaller "
                    + "than the real part of L at the corresponding real argument. This "
                    + "leaves the local factor with positive real part. The closed windows "
                    + "qualify because there B is at most one and the real value exceeds one."))),
                DescribeRole.Theorem))));

    private static Formula P => F.Id("p");
    private static Formula X => F.Id("x");
    private static Formula M => F.Id("m");
    private static Formula K => F.Id("k");
    private static Formula T => F.Id("t");
    private static Formula S => F.Id("s");
    private static Formula U => Call("Re", S);
    private static Formula V => Call("Im", S);
    private static Formula Both => Seq(Sp, Land, Sp);
    private static Formula Then => Seq(Sp, Implies, Sp);
    private static Formula Prime => All(P, F.Id("P"));
    private static Formula Harmonic => All(M, Num("Z"));
    private static Formula Index => All(K, Num("N"));
    private static Formula RealX => All(X, Num("R"));
    private static Formula RealT => All(T, Num("R"));
    private static Formula PositiveLine => Seq(Prime, RealX, D(0), Lt, X, Then, Harmonic);
    private static Formula Center => Call("c", P, M, K);
    private static Formula Ratio => Call("r", P, X);
    private static Formula Defect => Call("d", M, K);
    private static Formula LogP => Call("log", P);
    private static Formula Slope => Seq(PhiPower(2), LogP);
    private static Formula SquareGap =>
        new Formula.Power(Seq(Open, D(1), Minus, Ratio, Close), D(2));
    private static Formula PhiPower(int n) => new Formula.Power(Varphi, new Formula.Number(n));
    private static Formula AbsVal(Formula z) => Seq(Lvert, Sp, z, Sp, Rvert);
    private static Formula Dist(Formula y) => AbsVal(Seq(y, Minus, Center));
    private static Formula Bound(Formula a, Formula y) => Call("B", P, a, M, K, y);
    private static Formula Radius(Formula a) => Call("R", P, a, M, K);
    private static Formula Shift(Formula y) => Seq(X, Plus, F.Id("i"), y);
    private static Formula Local(Formula z) => Call("L", P, z);
    private static Formula Part(Formula z) => Call("Re", Local(z));
    private static Formula Safe(Formula z) =>
        Seq(D(0), Lt, Part(z), Both, Local(z), Neq, Sp, D(0));

    private static Formula Windows()
    {
        Formula half = Seq(All(S, Num("C")), X, Leq, Sp, U, Both);
        Formula j = F.Id("j");
        return Disp(new Formula.Aligned([
            Seq(PositiveLine, D(1), Lt, Part(X), Both),
            Seq(Lim, Underscore, Grp(K, To, Sp, Infty), Local(Shift(Center)), Eq, Local(X), Both),
            Seq(Open, Exists, Sp, j, InMacro, Sp, Num("N"), Comma, Sp, Index,
                j, Leq, Sp, K, Then, D(0), Lt, Radius(X), Close, Both),
            Seq(Index, Open, RealT, Part(X), Minus, Bound(X, T), Leq, Sp, Part(Shift(T)), Both),
            Seq(Open, Bound(X, T), Lt, Part(X), Then, Safe(Shift(T)), Close, Close, Both),
            Seq(Open, half, Dist(V), Leq, Sp, Radius(X), Then, Safe(S), Close, Both),
            Seq(half, Local(S), Eq, D(0), Then, Part(U), Leq, Sp, Bound(U, V), Both,
                Radius(X), Lt, Dist(V))
        ]));
    }

    private static Formula Overlap()
    {
        Formula z = F.Id("Z");
        Formula domain(int n) => Call("H", new Formula.Fraction(D(1), PhiPower(n)));
        Formula critical = new Formula.Fraction(D(1), Seq(D(2), PhiPower(2)));
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, z, Colon, Num("C"), To, Sp, Num("C"), Comma, Sp,
                Call("NF", z, domain(4)), Both),
            Seq(Open, All(S, domain(2)), Call("Z", S), Eq, Call("G", S), Close, Then),
            Seq(All(S, Num("C")), critical, Leq, Sp, U, Both, V, Neq, Sp, D(0), Both),
            Seq(Open, Prime, P, Leq, Sp, D(3), Then, Exists, Sp, M, InMacro, Sp, Num("Z"),
                Comma, Sp, Exists, Sp, K, InMacro, Sp, Num("N"), Comma, Sp,
                Bound(U, V), Lt, Part(U), Close, Then),
            Seq(Call("An", z, S), Both, Open, Call("Z", S), Eq, D(0), Sp, Iff, Sp,
                Call("zeta", Seq(PhiPower(2), S)), Eq, D(0), Sp, Lor, Sp,
                Call("zeta", Seq(PhiPower(3), S)), Eq, D(0), Close)
        ]));
    }

    private static Formula All(Formula x, Formula domain) =>
        Seq(Forall, Sp, x, InMacro, Sp, domain, Comma, Sp);
    private static Formula Num(string x) => Seq(Mathbb, Grp(F.Id(x)));
    private static Formula Call(string name, params Formula[] xs)
    {
        var pieces = new List<Formula> { Operatorname, Grp(F.Id(name)), Open };
        for (int i = 0; i < xs.Length; i++)
        {
            if (i != 0) pieces.Add(Comma);
            pieces.Add(xs[i]);
        }
        pieces.Add(Close);
        return Seq(pieces.ToArray());
    }
}
