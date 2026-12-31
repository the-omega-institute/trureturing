using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.EulerGerm;

internal sealed class GoldenGermO5DichotomyDocument : IScribeDocumentDefinition
{
    private const string Path = "D5/S3/Analytic/EulerGerm/GoldenGermO5Dichotomy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every meromorphic continuation of the golden Euler germ has positive finite "
        + "order at the same off-line point. Changing isolated values hides the zero.",
        H("Zero orders and point values of the golden Euler germ"),
        Blocks(
            Paragraph(Text(
                "Let phi be the golden ratio, a = 1/phi^2, b = 1/(2 phi^3) and "
                + "l = 1/(2 phi^2). Write H(t) for Re(s) > t, U for H(0) and B for "
                + "the open band b < Re(s) < a. The open disk D has radius 1/10^8 "
                + "and center 23815329946211908/10^17 + i 5256712292901926/10^15.")),
            Paragraph(Text(
                "Set beta(v) = floor((v+1)phi) - 1 - v(1-phi). The sum of p^(-s beta(v)) "
                + "over integers v starting at zero is L(p,s). Write G(s) for the product "
                + "of L(p,s) over primes and P(s) for the product over natural p starting "
                + "at zero with factor L(p,s) at primes and 1 elsewhere.")),
            Paragraph(Text(
                "Mer and NF on U mean meromorphy and meromorphy in normal form. At a point, "
                + "NF denotes local normal form, Cont continuity and An complex analyticity. "
                + "Ord is the meromorphic order, with infinity for the zero germ. "
                + "Limit(Z,z,0) means that Z tends to zero as s tends to z with s distinct "
                + "from z.")),
            Describe.Lean(
                DescribeId.Create("forced-order"),
                DeclarationHandle.Create(Path + "golden_germ_meromorphic_offline_zero"),
                H("A common zero of the punctured germs"),
                StatementSource.FromAuthor(Forced()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The factor at two has a zero in D. Bounding both coordinates by "
                        + "the radius puts the real part between 1/5 and 1/3 and the "
                        + "imaginary part above zero. Since phi squared equals phi plus "
                        + "one and 8/5 < phi < 2, this point lies strictly between l and a.")),
                    Paragraph(Text(
                        "Inserting unit factors gives G = P. The product is analytic on "
                        + "H(a), so normalization there leaves it unchanged. The nonreal "
                        + "zero criterion makes the normalized function analytic and zero "
                        + "at z. Its punctured limit carries over to Z, giving positive "
                        + "order. The order at 1/phi^3 is minus one, so connectedness "
                        + "excludes infinite order anywhere in U.")),
                    Paragraph(Text(
                        "Continuity at z forces the value to equal the limit. Normal form "
                        + "and positive order imply analyticity there. In each implication "
                        + "the same z contradicts localization to the line Re(s) = l."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("isolated-values"),
                DeclarationHandle.Create(Path + "golden_germ_bare_meromorphic_o5_evasion"),
                H("Changing all off-line zero values in the band"),
                StatementSource.FromAuthor(Surgery()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take punctured neighborhoods of w. "
                        + "Isolated(N,w) means N is nonzero throughout some such neighborhood. "
                        + "Same(Z,N,w) means equality throughout some such neighborhood. "
                        + "Patch(N,w) is 1 if w belongs to B, Re(w) differs from l and "
                        + "N(w) = 0. In every other case it is N(w).")),
                    Paragraph(Text(
                        "Choose the normal continuation N. Finite order isolates its zero "
                        + "values throughout U. Hence Z given by Patch has the same "
                        + "punctured germ at each point, preserving meromorphy and order. "
                        + "On H(a) no value changes. Inside B a zero value can remain only "
                        + "on the line.")),
                    Paragraph(Text(
                        "Normal form assigns zero also at poles. Every changed point has "
                        + "nonzero order, positive precisely at analytic zeros of N. "
                        + "Continuity of Z there would give punctured limit 1 and order "
                        + "zero. At the common point in D the order is positive even "
                        + "though the new value is 1."))),
                DescribeRole.Theorem))));

    private static Formula Point => F.Id("z");
    private static Formula Arg => F.Id("w");
    private static Formula Func => F.Id("Z");
    private static Formula Normal => F.Id("N");
    private static Formula Line => F.Id("l");
    private static Formula RealPart => Call("Re", Arg);
    private static Formula Both => Seq(Sp, Land, Sp);
    private static Formula Then => Seq(Sp, Implies, Sp);
    private static Formula Order(Formula x) => Call("Ord", Func, x);
    private static Formula Function(Formula q, Formula f) =>
        Seq(q, Sp, f, Colon, Num("C"), To, Sp, Num("C"), Comma, Sp);
    private static Formula Original => All(F.Id("s"), Call("H", F.Id("a")));
    private static Formula Agreement(string product) =>
        Seq(Open, Original, Call("Z", F.Id("s")), Eq, Call(product, F.Id("s")), Close);
    private static Formula Disk =>
        Seq(Exists, Sp, Point, InMacro, Sp, F.Id("D"), Comma, Sp,
            Call("L", D(2), Point), Eq, D(0), Both);
    private static Formula Bounds =>
        Seq(F.Id("b"), Lt, Call("Re", Point), Both, Line, Lt, Call("Re", Point), Both,
            Call("Re", Point), Lt, F.Id("a"), Both);
    private static Formula Nonreal => Seq(Call("Im", Point), Neq, Sp, D(0), Both);
    private static Formula Positive =>
        Seq(D(0), Lt, Order(Point), Both, Order(Point), Neq, Sp, Infty);
    private static Formula Failure(Formula condition) =>
        Seq(Neg, Open, All(Arg, F.Id("B")), condition, Then, RealPart, Eq, Line, Close);
    private static Formula Loss(Formula x) =>
        Seq(Neg, Sp, Call("Cont", Func, x), Both, Neg, Sp, Call("An", Func, x));

    private static Formula Forced()
    {
        Formula cont = Call("Cont", Func, Point), nf = Call("NF", Func, Point);
        Formula zero = Seq(Call("Z", Point), Eq, D(0));
        Formula value(string guard) =>
            Failure(Seq(Call(guard, Func, Arg), Both, Call("Z", Arg), Eq, D(0)));
        return Disp(new Formula.Aligned([
            Seq(Disk, Bounds, Call("Re", Point), Neq, Sp, Line, Both, Nonreal),
            Seq(Function(Forall, Func), Call("Mer", Func, F.Id("U")), Then),
            Seq(Open, Agreement("G"), Sp, Lor, Sp, Agreement("P"), Close, Then),
            Seq(Positive, Both, Call("Limit", Func, Point, D(0)), Both),
            Seq(Open, cont, Then, zero, Close, Both, Open, nf, Then,
                Call("An", Func, Point), Both, zero, Close, Both),
            Seq(Failure(Seq(D(0), Lt, Order(Arg))), Both),
            Seq(Open, cont, Then, value("Cont"), Close, Both),
            Seq(Open, nf, Then, value("An"), Close)
        ]));
    }

    private static Formula Surgery()
    {
        Formula s = F.Id("s"), u = F.Id("U");
        return Disp(new Formula.Aligned([
            Seq(Function(Exists, Func), Call("Mer", Func, u), Both),
            Seq(Open, Original, Call("Z", s), Eq, Call("G", s), Both,
                Call("Z", s), Eq, Call("P", s), Close, Both),
            Seq(Open, All(Arg, F.Id("B")), Call("Z", Arg), Eq, D(0), Then,
                RealPart, Eq, Line, Close, Both),
            Seq(Function(Exists, Normal), Call("NF", Normal, u), Both,
                Open, Original, Call("N", s), Eq, Call("G", s), Close, Both),
            Seq(Open, All(Arg, u), Call("Ord", Normal, Arg), Neq, Sp, Infty, Both,
                Call("Isolated", Normal, Arg), Both),
            Seq(Call("Same", Func, Normal, Arg), Both,
                Order(Arg), Eq, Call("Ord", Normal, Arg), Close, Both),
            Seq(Open, All(Arg, Num("C")), Call("Z", Arg), Eq, Call("Patch", Normal, Arg),
                Close, Both),
            Seq(Open, All(Arg, F.Id("B")), RealPart, Neq, Sp, Line, Then,
                Call("N", Arg), Eq, D(0), Then),
            Seq(Call("Z", Arg), Eq, D(1), Both, Order(Arg), Neq, Sp, Infty, Both,
                Order(Arg), Neq, Sp, D(0), Both),
            Seq(Open, D(0), Lt, Order(Arg), Sp, Iff, Sp, Call("An", Normal, Arg), Close,
                Both, Loss(Arg), Close, Both),
            Seq(Disk, Bounds, Nonreal),
            Seq(Call("N", Point), Eq, D(0), Both, Call("Z", Point), Eq, D(1), Both,
                Positive, Both, Loss(Point))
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
