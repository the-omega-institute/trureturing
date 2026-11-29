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
                + "half-line with Lebesgue measure. For N natural, V_N is the finite "
                + "synthesis with columns f_1 through f_N. The coefficient space is C^N "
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
            Paragraph(Text(
                "The statement includes N=0 and assumes no Riemann hypothesis. "
                + "Its Gram kernel is consequently zero, so finite-dimensional Gram inversion "
                + "applies. Quantitative lower spectral bounds and limiting density "
                + "require further estimates and are not asserted here.")))));
}
