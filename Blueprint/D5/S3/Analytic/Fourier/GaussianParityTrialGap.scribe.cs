using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class GaussianParityTrialGapDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Analytic/Fourier/GaussianParityTrialGap";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed difference of the even and odd trial values has an all-offset cubic error bound.",
        H("Parity trial values at a sinc zero"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("trial-gap-cubic-remainder"),
                DeclarationHandle.Create(Owner + ".abs_trial_gap_sub_quadratic_le"),
                H("Finite cubic remainder on the unit window"),
                StatementSource.FromAuthor(Disp(Bound())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take b > 0 with sin(2b) = 0 and any real offset u. "
                        + "Write Ie and Io for the means of cos(bx) cos((b+u)x) and sin(bx) sin((b+u)x), respectively, "
                        + "with measure dx/2 on [−1,1]. The corresponding trial values are twice their squares.")),
                    Paragraph(Text(
                        "The centered cosine-product integral gives Ie after normalization. "
                        + "For Io, apply product-to-sum and the normalized cosine mean. This gives "
                        + "Ie = (sinc(u) + sinc(2b+u))/2 and Io = (sinc(u) − sinc(2b+u))/2. "
                        + "Thus the signed trial gap is 2 sinc(u) sinc(2b+u), with sinc(0) = 1.")),
                    Paragraph(Text(
                        "When |u| ≤ b, the positive denominator 2b+u is at least b. "
                        + "Sine addition and the identity sin(u) = u sinc(u) give the gap as "
                        + "2 cos(2b) u sinc(u)²/(2b+u), including at u = 0. "
                        + "The quadratic lower bound 1 − u²/6 ≤ sinc(u) from DyadicOffAxisFloor.real_sinc_lower "
                        + "and the bound |sinc(u)| ≤ 1 give |sinc(u)²−1| ≤ u²/3. "
                        + "Replacing sinc(u)² by one costs at most 2|u|³/(3b). The remaining rational error "
                        + "has magnitude |u|³/(2b²(2b+u)), at most |u|³/(2b³).")),
                    Paragraph(Text(
                        "When |u| > b, the exact gap has magnitude at most two. "
                        + "Writing r = |u|/b, the total error is at most 2 + r + r²/2 ≤ 7r³/2. "
                        + "This estimate applies also at u = −2b, where the sinc factor takes its defined value."))),
                DescribeRole.Theorem))));

    private static Formula Par(Formula body) => Seq(Open, body, Close);

    private static Formula Bound()
    {
        var b = F.Id("b");
        var u = F.Id("u");
        var even = new Formula.Power(F.Id("Ie"), D(2));
        var odd = new Formula.Power(F.Id("Io"), D(2));
        var gap = Multiply(D(2), Par(Seq(even, Minus, odd)));
        var cosine = new Formula.FunctionCall(FormulaIdentifier.Create("cos"), [Multiply(D(2), b)]);
        var linear = new Formula.Fraction(u, b);
        var quadratic = new Formula.Fraction(new Formula.Power(u, D(2)),
            Multiply(D(2), new Formula.Power(b, D(2))));
        var error = new Formula.Absolute(Seq(gap, Minus, Multiply(cosine, Par(Seq(linear, Minus, quadratic)))));
        var cubic = new Formula.Power(new Formula.Absolute(u), D(3));
        var constant = Add(new Formula.Fraction(D(2), Multiply(D(3), b)),
            new Formula.Fraction(D(7), Multiply(D(2), new Formula.Power(b, D(3)))));
        return new Formula.Relation(error, FormulaRelationOperator.LessThanOrEqual, Multiply(Par(constant), cubic));
    }
}
