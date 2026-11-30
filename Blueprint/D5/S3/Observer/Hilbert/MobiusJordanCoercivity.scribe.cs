using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class MobiusJordanCoercivityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/MobiusJordanCoercivity.";
    private static Formula Nats => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula N => F.Id("N");
    private static Formula B => F.Id("b");
    private static Formula Sub(Formula a, Formula b) => Seq(a, Underscore, Grp(b));
    private static Formula Sq(Formula x) => Seq(Lvert, Sp, x, Rvert, Sp, Caret, Grp(D(2)));
    private static Formula Window(Formula n) => Seq(D(1), Le, Sp, n, Le, Sp, N);
    private static Formula Sum(Formula condition, Formula body) =>
        Seq(F.Sum, Underscore, Grp(condition), body);
    private static Formula Transform(Formula d) => Seq(Sub(F.Id("X"), N),
        Open, B, Semi, d, Close);
    private static Formula Jordan(Formula d) => Seq(Sub(F.Id("J"), D(2)), Open, d, Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Jordan weights control the weighted finite multiples transform with exact factor five halves.",
        H("Jordan-weighted finite inversion"), Blocks(
            Paragraph(Text(
                "Let b be a complex sequence, and let X_N(b;d) be the sum of b_n over "
                + "the positive multiples of d not exceeding N. The Jordan function is the "
                + "existing real-parameter function evaluated at two: "
                + "J_2(d)=d^2 product_(p|d)(1-p^(-2)), with prime p. "
                + "All coefficients and transforms in the estimate belong to this same sequence.")),
            Describe.Lean(DescribeId.Create("jordan-weighted-multiple-coercivity"),
                DeclarationHandle.Create(Prefix + "weighted_jordan_coercivity"),
                H("Universal Jordan energy estimate"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, N, InMacro, Sp, Nats, Comma, Sp,
                    Forall, Sp, B, Colon, Nats, To, Sp, Complexes, Comma, Sp,
                    Sum(Window(F.Id("n")), Seq(F.Id("n"), Caret, Grp(D(3)),
                        Sq(Sub(B, F.Id("n"))))), Le, Sp,
                    Frac, Grp(D(5)), Grp(D(2)), N,
                    Sum(Window(F.Id("d")), Seq(Jordan(F.Id("d")),
                        Sq(Transform(F.Id("d")))))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text(
                        "Finite Mobius inversion first bounds the coefficient sum by "
                        + "N sum_(d<=N) A(d)|X_N(b;d)|^2, where "
                        + "A(d)=sum_(n|d)n^2 |mu(d/n)|^2. Reversing the divisors and "
                        + "using the squarefree support of mu gives "
                        + "A(d)=d^2 product_(p|d)(1+p^(-2)). "
                        + "The finite product is obtained by expanding over subsets of "
                        + "the distinct prime factors; no infinite signed Mobius sum is used.")),
                    Paragraph(Text(
                        "Each positive prime factor contributes a ratio "
                        + "(1+p^(-2))/(1-p^(-2)) greater than one. The product over "
                        + "any finite prime set is therefore at most the complete real "
                        + "Euler product zeta(2)^2/zeta(4)=5/2. Thus A(d)<=(5/2)J_2(d). "
                        + "Multiplication by the nonnegative squared transform and summation "
                        + "give the asserted estimate. At d=0 both weights are zero, "
                        + "and at N=0 both coefficient sums are empty."))), DescribeRole.Theorem),
            Paragraph(Text(
                "For Nyman coefficients c_n one may set b_n=c_n/n^2 on the positive "
                + "window; the left side then becomes sum_(n<=N)|c_n|^2/n. "
                + "Identifying the Jordan energy with the complete divisor-jump energy "
                + "still requires the Jordan divisor identity and the infinite lcm "
                + "Gram expansion. This estimate alone asserts neither the "
                + "75/pi^2 actual-synthesis norm bound nor a Gram eigenvalue bound.")))));
}
