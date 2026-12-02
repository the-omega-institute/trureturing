using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class MobiusMultiplesCoercivityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/MobiusMultiplesCoercivity.";
    private static Formula Nats => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula C => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula N => F.Id("N");
    private static Formula B => F.Id("b");
    private static Formula Sub(Formula a, Formula b) => Seq(a, Underscore, Grp(b));
    private static Formula At(Formula n) => Sub(B, n);
    private static Formula Call(Formula f, Formula x) => Seq(f, Open, x, Close);
    private static Formula X(Formula n) => Call(Sub(F.Id("X"), N), Seq(B, Semi, n));
    private static Formula A(Formula d) => Call(F.Id("A"), d);
    private static Formula Sq(Formula x) => Seq(Lvert, Sp, x, Rvert, Sp, Caret, Grp(D(2)));
    private static Formula Mu(Formula x) => Call(Seq(Operatorname, Grp(F.Id("mu"))), x);
    private static Formula Bind => Seq(Forall, Sp, N, InMacro, Sp, Nats, Comma, Sp,
        Forall, Sp, B, Colon, Nats, To, Sp, C, Comma, Sp);
    private static Formula PosWindow(Formula n) => Seq(D(1), Le, Sp, n, Le, Sp, N);
    private static Formula Sum(Formula condition, Formula body) => Seq(F.Sum, Underscore,
        Grp(condition), body);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite upper-divisibility inversion yields a weighted energy estimate with linear cutoff loss.",
        H("Weighted finite multiples inversion"), Blocks(
            Paragraph(Text(
                "All sums use the same natural cutoff N and the same complex coefficient sequence b. "
                + "Only positive indices at most N enter. Let mu be the ordinary integer Mobius function. "
                + "The square of its complex absolute value is its pointwise real square.")),
            Describe.Lean(DescribeId.Create("finite-multiple-transform"),
                DeclarationHandle.Create(Prefix + "multipleTransform"), H("Truncated multiples transform"),
                StatementSource.FromAuthor(Disp(Seq(Bind, Forall, Sp, F.Id("n"), InMacro, Sp,
                    Nats, Comma, Sp, X(F.Id("n")), Eq,
                    Sum(Seq(PosWindow(F.Id("d")), Comma, F.Id("n"), Mid, Sp, F.Id("d")),
                        At(F.Id("d")))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "X_N(b;n) sums b_d over the positive multiples of n not exceeding N. "
                    + "For n positive it is equally sum_(1<=k<=N/n)b_(n*k). At n=0 the "
                    + "filtered positive window is empty."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("mobius-divisor-energy-weight"),
                DeclarationHandle.Create(Prefix + "mobiusDivisorWeight"), H("Exact divisor weight"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, F.Id("d"), InMacro, Sp, Nats,
                    Comma, Sp, A(F.Id("d")), Eq,
                    Sum(Seq(F.Id("n"), Mid, Sp, F.Id("d")), Seq(F.Id("n"), Caret, Grp(D(2)),
                        Sq(Mu(Seq(Frac, Grp(F.Id("d")), Grp(F.Id("n")))))))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The sum is over the positive divisors of d; at d=0 the divisor set is "
                    + "empty by convention. Thus A(d)=sum_(n|d)n^2 mu(d/n)^2."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weighted-multiple-inversion-energy"),
                DeclarationHandle.Create(Prefix + "weighted_multiple_inversion"),
                H("Linear cutoff estimate"),
                StatementSource.FromAuthor(Disp(Seq(Bind,
                    Sum(PosWindow(F.Id("n")), Seq(F.Id("n"), Caret, Grp(D(3)), Sq(At(F.Id("n"))))),
                    Le, Sp, N,
                    Sum(PosWindow(F.Id("d")), Seq(A(F.Id("d")), Sq(X(F.Id("d")))))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Finite Mobius inversion on multiples gives b_n=sum_(n|d,d<=N)mu(d/n)X_N(b;d). "
                    + "The coefficient of b_r in the expanded sum is sum_(n|d|r)mu(d/n), "
                    + "equal to one for r=n and zero otherwise. The proof uses the standard "
                    + "Mobius-zeta convolution cancellation after the exact substitution d=n*k.")),
                    Paragraph(Text(
                    "Cauchy-Schwarz over precisely floor(N/n) multiples bounds |b_n|^2 by "
                    + "floor(N/n) times sum_(n|d,d<=N)mu(d/n)^2 |X_N(b;d)|^2. "
                    + "The arithmetic row budget n floor(N/n)<=N then gives the factor N "
                    + "after multiplication by n^3. Interchanging the two finite sums produces "
                    + "the exact divisor weight A(d). No harmonic sum is introduced. "
                    + "The estimate includes N=0, when both sides vanish."))), DescribeRole.Theorem),
            Paragraph(Text(
                "For finite Nyman coefficients c_n, set b_n=c_n/n^2 on the positive window. "
                + "Then the left side becomes sum_(n<=N)|c_n|^2/n. Converting the right "
                + "side into the complete jump energy further requires A(d)<=(5/2)J_2(d), "
                + "the Jordan divisor identity and the actual jump-energy Gram expansion. "
                + "The estimate above proves the finite inversion and row-budget step; "
                + "it does not prove the numerical (15/pi^2)N jump bound or "
                + "the (75/pi^2)N actual-synthesis coercivity theorem.")))));
}
