using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyWindowSincTraceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A lower bound for the positive-frequency energy of a shifted sinc square.",
        H("Shifted sinc-square energy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shifted-sinc-square-energy"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyWindowSincTrace.shifted_sinc_sq_energy_ge"),
                H("Exponential weight on the positive ray"),
                StatementSource.FromAuthor(Disp(Bound())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The sinc function is sin(t)/t with value one at zero. On the band of radius R about "
                        + "the shift, evenness pairs the two exponential weights and bounds their mean below "
                        + "by the weight at the center. Each tail of the full-line sinc-square mass pi is at "
                        + "most 1/R by integration of the inverse square.")),
                    Paragraph(Text(
                        "For a Cauchy probability window of half-width A, set r = 2/A and R = pi times "
                        + "a positive integer. The integral then gives the quadratic form of the corresponding "
                        + "plane wave on the rescaled unit window."))),
                DescribeRole.Theorem))));

    private static Formula Par(Formula body) => Seq(Open, body, Close);

    private static Formula Weight(Formula r, Formula x) =>
        Multiply(r, Seq(F.Exp, Sp, Par(Seq(Minus, Multiply(r, x)))));

    private static Formula Bound()
    {
        var r = F.Id("r");
        var radius = F.Id("R");
        var s = F.Id("s");
        var sinc = new Formula.FunctionCall(FormulaIdentifier.Create("sinc"), [Seq(s, Minus, radius)]);
        var lower = Multiply(Weight(r, radius), Par(Seq(F.Pi, Sp, Minus, new Formula.Fraction(D(2), radius))));
        var integral = Seq(F.Int, Underscore, Grp(D(0)), Caret, Grp(Infty), Sp,
            Multiply(Weight(r, s), new Formula.Power(sinc, D(2))), Sp, F.Id("d"), s);
        var inequality = new Formula.Relation(lower, FormulaRelationOperator.LessThanOrEqual, integral);
        return Seq(Forall, Sp, r, Comma, radius, Colon, Mathbb, Grp(F.Id("R")), Comma, Sp,
            D(0), Lt, Sp, r, Implies, Sp, D(0), Lt, Sp, radius, Implies, Sp, inequality);
    }
}
