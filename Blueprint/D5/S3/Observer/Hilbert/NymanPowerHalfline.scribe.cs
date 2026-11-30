using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanPowerHalflineDocument : IScribeDocumentDefinition
{
    private static Formula Sq(Formula value) => Seq(value, Caret, Grp(D(2)));

    private static Formula Coefficient => Seq(F.Id("c"), Underscore, Grp(F.Id("n")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite Nyman synthesis on the positive half-line controls the coefficient energy with weights 1/n on powers of any integer base.",
        H("Half-line lower bound for power-supported Nyman synthesis"),
        Blocks(
            Paragraph(Text("Let p be an integer at least two and N a natural cutoff. " +
                "Take complex coefficients c_n for 1 <= n <= N that vanish outside powers of p. " +
                "The exponent zero includes the index one. T is the actual finite synthesis " +
                "taking c to the function that sums c_n times the fractional part of 1/(nx) " +
                "for x>0, with Lebesgue measure on the positive real half-line.")),
            Describe.Lean(
                DescribeId.Create("power-synthesis-lower"),
                DeclarationHandle.Create(
                    "D5/S3/Observer/Hilbert/NymanPowerHalfline.power_synthesis_lower"),
                H("Uniform lower bound"),
                StatementSource.FromAuthor(Disp(Seq(
                    Frac, Grp(D(1)), Grp(D(1, 8, 2)), Sp,
                    Sum, Underscore, Grp(Seq(F.Id("n"), Eq, D(1))), Caret, Grp(F.Id("N")), Sp,
                    Frac, Grp(Sq(Seq(Lvert, Sp, Coefficient, Rvert))), Grp(F.Id("n")), Sp,
                    Le, Sp, Sq(Seq(Lvert, Lvert, Sp, F.Id("T"), F.Id("c"), Rvert, Rvert))))),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/baezduartebalazardlandreausaias2005autocorrelation")),
                Blocks(
                    Paragraph(Text("Put t=1/x and b_a=c_(p^a)/p^a. The squared norm equals the integral of the squared modulus of the synthesis in reciprocal coordinates " +
                        "with density 1/t^2. At scale q=floor(p/2)*p^a, " +
                        "the difference between t and t+q for q/2<t<q cancels the terms up to " +
                        "exponent a. The terms above a are linear on this pair of windows, so " +
                        "the difference reads q times their coefficient tail in the b coordinates.")),
                    Paragraph(Text("The two window families are separately disjoint. Integrating " +
                        "their pointwise difference bound controls the weighted tails simultaneously. " +
                        "The cell 0<t<1 supplies the initial tail, and differences of consecutive " +
                        "tails recover b. This gives the asserted coefficient weight with a " +
                        "constant uniform in p and N. The result also covers composite bases, " +
                        "the empty cutoff and the zero vector. The argument gives 1/182 and " +
                        "leaves sharpness for the half-line synthesis undetermined."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanGramLower"))
        ]));
}
