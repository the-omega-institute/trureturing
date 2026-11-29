using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanFiniteSynthesisInjectiveDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/NymanFiniteSynthesisInjective.";
    private static Formula N => F.Id("N");
    private static Formula C => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula CN => Seq(C, Caret, Grp(N));
    private static Formula Sub(string s) => Seq(F.Id(s), Underscore, Grp(N));
    private static Formula BindN => Seq(Forall, Sp, N, InMacro, Sp,
        Mathbb, Grp(F.Id("N")), Comma, Sp);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integer reciprocal cells determine all coefficients in a finite Nyman synthesis.",
        H("Nondegeneracy of finite Nyman synthesis"),
        Blocks(
            Paragraph(Text(
                "Let f_n be the complex L2 class of x |-> fract(1/(n*x)) on the positive "
                + "half-line with Lebesgue measure. For N natural, V_N is the existing finite "
                + "synthesis with columns f_1 through f_N. Write G_N = V_N* V_N, "
                + "b_N = V_N* chi, and d_N = dist(chi, range(V_N)), where chi is the "
                + "indicator of (0,1), of squared norm one. The coefficient space is C^N "
                + "with its usual Hermitian inner product.")),
            Describe.Lean(
                DescribeId.Create("nyman-finite-synthesis-injective"),
                DeclarationHandle.Create(Prefix + "synthesis_injective"),
                H("Recovery of finite coefficients"),
                StatementSource.FromAuthor(Disp(Seq(BindN,
                    Forall, Sp, F.Id("c"), Comma, F.Id("d"), InMacro, Sp, CN, Comma, Sp,
                    Sub("V"), F.Id("c"), Sp, Eq, Sp, Sub("V"), F.Id("d"), Sp,
                    Rightarrow, Sp, F.Id("c"), Sp, Eq, Sp, F.Id("d")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a vanishing synthesis, put A = sum c_i/(i+1) and "
                    + "B_m = sum c_i floor(m/(i+1)). On the interval "
                    + "(1/(m+1), 1/(m+1/2)), the literal representative equals A/x - B_m. "
                    + "Each interval has positive measure, so it contains a point where this "
                    + "representative is zero. The cell m=0 gives A=0, and all cells then "
                    + "give B_m=0. Inductively, after c_0 through c_(k-1) vanish, "
                    + "B_(k+1)=c_k: the higher-index integer quotients vanish. This recovers "
                    + "every coefficient without evaluating an arbitrary L2 class at a point."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nyman-finite-inverse-distance"),
                DeclarationHandle.Create(Prefix + "finite_gram_distance_inverse"),
                H("Ordinary inverse in the actual distance formula"),
                StatementSource.FromAuthor(Disp(Seq(BindN,
                    Exists, Sp, F.Id("G"), Colon, CN, Equiv, Underscore, Grp(C), CN,
                    Comma, Sp, F.Id("G"), Sp, Eq, Sp, Sub("G"), Sp, Land, Sp,
                    Sub("d"), Caret, Grp(D(2)), Sp, Eq, Sp, D(1), Minus,
                    Langle, Sp, Sub("b"), Comma, Sp, F.Id("G"), Caret,
                    Grp(Minus, D(1)), Sub("b"), Rangle))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Injectivity identifies the Gram kernel with zero. Finite-dimensional "
                    + "injectivity gives a linear equivalence G with underlying map G_N; "
                    + "its ordinary inverse therefore gives the previously established "
                    + "Gram distance formula. The equality is in C, with the real squared "
                    + "distance coerced into C, and the inner product is conjugate-linear "
                    + "in its first argument. Both theorems include N=0 and use no "
                    + "Riemann-hypothesis assumption. No uniform lower spectral bound or "
                    + "limiting density conclusion is asserted."))), DescribeRole.Theorem))));
}
