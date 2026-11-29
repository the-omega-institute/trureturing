using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanJumpEnergyGramDocument : IScribeDocumentDefinition
{
    private static Formula N => F.Id("N");
    private static Formula M => F.Id("m");
    private static Formula I => F.Id("i");
    private static Formula J => F.Id("j");
    private static Formula C => F.Id("c");

    private static Formula Sub(Formula x, Formula i) => Seq(x, Underscore, Grp(i));
    private static Formula Sq(Formula x) => Seq(x, Caret, Grp(D(2)));
    private static Formula Div(Formula x, Formula y) => Seq(Frac, Grp(x), Grp(y));
    private static Formula NormSq(Formula x) => Sq(Seq(Lvert, Sp, x, Rvert));
    private static Formula SumTo(Formula i, Formula last) =>
        Seq(Sum, Underscore, Grp(i, Eq, D(1)), Caret, Grp(last));
    private static Formula Lcm =>
        Seq(Operatorname, Grp(F.Id("lcm")), Open, I, Comma, J, Close);
    private static Formula Jump =>
        Seq(Sub(F.Id("J"), M), Open, C, Close);
    private static Formula Pair =>
        Seq(Re, Open, Overline, Grp(Sub(C, I)), Sub(C, J), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The complete Nyman divisor-jump energy equals a finite arithmetic quadratic form.",
        H("Arithmetic Gram form of the Nyman divisor jumps"),
        Blocks(
            Paragraph(Text("For a complex coefficient vector c of length N and a positive integer m, "
                + "J_m(c) is the sum of c_i over 1 <= i <= N with i dividing m, divided by m.")),
            Describe.Lean(
                DescribeId.Create("nyman-jump-energy-gram"),
                DeclarationHandle.Create(
                    "D5/S3/Observer/Hilbert/NymanJumpEnergyGram.jump_energy_eq_gram"),
                H("Complete jump energy"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, N, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
                    Forall, Sp, C, InMacro, Sp, Mathbb, Grp(F.Id("C")), Caret, Grp(N), Comma, Sp,
                    SumTo(M, Infty), NormSq(Jump), Eq, Div(Sq(Pi), D(6)),
                    SumTo(I, N), SumTo(J, N), Div(Pair, Sq(Lcm))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Expanding the jump norm squared gives a finite sum over ordered "
                        + "pairs of source indices. Each pair contributes the real part of the product "
                        + "of the conjugated first coefficient and the second coefficient whenever "
                        + "both indices divide m. The common support is the positive multiples of "
                        + "their least common multiple.")),
                    Paragraph(Text("Reindexing the inverse-square series on that support by positive "
                        + "integers gives the Basel sum divided by the squared least common multiple. "
                        + "Every pair series converges, so their finite sum yields the complete energy. "
                        + "For N=0 both sides vanish."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(
            GidRef.Create("D5/S3/Observer/Hilbert/BalazardReciprocalCells"))]));
}
