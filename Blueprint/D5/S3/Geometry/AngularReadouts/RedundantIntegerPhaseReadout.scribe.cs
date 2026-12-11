using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class RedundantIntegerPhaseReadoutDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/AngularReadouts/RedundantIntegerPhaseReadout";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A centered Bézout row gives the sharp inverse factor for two coprime phase readings. "
        + "For the readings at multipliers 3, 5 and 7, the metric factor is 2 and the least integer row cost is 3.",
        H("Sharp inverse factors for redundant integer phase readings"),
        Blocks(
            Paragraph(Text(
                "Work on the unit additive circle ℝ/ℤ. Write [r] for the phase represented by r, "
                + "and ‖x‖ for its distance to zero. The observations are integer multiples of a phase, "
                + "with the maximum metric on the observations. Translation invariance and additivity "
                + "reduce a comparison of two phases to the norm of their difference.")),
            Describe.Lean(
                DescribeId.Create("coprime-pair-sharp-inverse-factor"),
                DeclarationHandle.Create(Owner + ".coprime_pair_sharp_inverse_factor"),
                H("Two positive coprime multipliers"),
                StatementSource.FromAuthor(PairStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take positive coprime natural numbers p and q, and put N = p + q. "
                        + "There exist integers u and v as displayed. The integer least element ranges "
                        + "over row costs with integer coefficients a and b. The real least element ranges "
                        + "over nonnegative real factors C whose bound holds for every circle phase x. "
                        + "The last line gives the attaining phase.")),
                    Paragraph(Text(
                        "Shift any Bézout row along integer multiples of (q, −p) to center s = u − v "
                        + "modulo N. The positive multipliers and weighted sum one force the coefficients "
                        + "to have opposite signs or include zero, so the row cost is |s|. Every Bézout row "
                        + "recovers x from px and qx. The triangle inequality gives a metric bound with "
                        + "its absolute row sum as factor.")),
                    Paragraph(Text(
                        "The identities ps = 1 − Nv and qs = Nu − 1 give readings [1/N] and [−1/N] "
                        + "at [s/N]. Centering gives input norm |s|/N. Negating the phase preserves the "
                        + "three norms, yielding the displayed positive representative. The row equation "
                        + "would force N to divide one if s were zero. Since N ≥ 2, the witness is nonzero "
                        + "and both observed norms equal 1/N. Its ratio forces the lower bound for every "
                        + "metric factor and hence for every integer row cost."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-five-seven-sharp-inverse-factor"),
                DeclarationHandle.Create(Owner + ".three_five_seven_sharp_inverse_factor"),
                H("Metric and integer recovery for multipliers 3, 5 and 7"),
                StatementSource.FromAuthor(TripleStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The first least element is over nonnegative real factors valid for every circle "
                        + "phase x. The second is over integer row costs with integer coefficients a, b and c. "
                        + "The phase w = [2/5] attains the metric factor.")),
                    Paragraph(Text(
                        "For a nonzero phase use a shortest lift, negating it if necessary to obtain "
                        + "0 < r ≤ 1/2. If all three observation norms were below r/2, the nearest "
                        + "integers a, b and c to 3r, 5r and 7r would satisfy the strict intervals "
                        + "5r < 2a < 7r, 9r < 2b < 11r and 13r < 2c < 15r. The first forces a = 1 "
                        + "and 2/7 < r < 2/5. The second forces b = 2 and r > 4/11. The last then "
                        + "places c strictly between 2 and 3. At the attaining input, the real readings "
                        + "6/5, 2 and 14/5 differ from integers by 1/5, 0 and −1/5.")),
                    Paragraph(Text(
                        "An integer reconstruction row has 3a + 5b + 7c = 1. Its absolute row sum "
                        + "is odd by reduction modulo two. A row of cost one selects a single signed "
                        + "multiplier, which cannot equal one. The row (2, −1, 0) attains cost three."))),
                DescribeRole.Theorem))));

    private static Formula Norm(Formula value) => Seq(Vert, Vert, Sp, value, Sp, Vert, Vert, Sp);
    private static Formula Abs(Formula value) => Seq(Lvert, Sp, value, Sp, Rvert, Sp);
    private static Formula Ratio(Formula num, Formula den) => Seq(Frac, Grp(num), Grp(den));
    private static Formula Phase(Formula lift) => Seq(OpenBracket, lift, CloseBracket);
    private static Formula MaxPair(Formula left, Formula right) => Seq(Max, Open, left, Comma, right, Close);
    private static Formula LeastMetric(Formula observed) =>
        Seq(Min, Sp, OpenBrace, F.Id("C"), Sp, Mid, Sp, D(0), Leq, Sp, F.Id("C"), Sp, Land, Sp,
            Forall, Sp, F.Id("x"), Comma, Sp, Norm(F.Id("x")), Leq, Sp, F.Id("C"), observed, CloseBrace);

    private static Formula PairStatement()
    {
        var p = F.Id("p"); var q = F.Id("q"); var n = F.Id("N");
        var u = F.Id("u"); var v = F.Id("v"); var s = F.Id("s");
        var a = F.Id("a"); var b = F.Id("b"); var x = F.Id("x"); var w = F.Id("w");
        var cost = Abs(s);
        var height = Ratio(cost, n);
        var reading = Ratio(D(1), n);
        return Disp(Seq(Begin, Grp(F.Id("aligned")),
            Amp, Exists, Sp, u, Comma, v, Comma, Quad, Sp, s, Eq, u, Minus, v, Comma, Quad, Sp,
            p, u, Plus, q, v, Eq, D(1), Comma, Quad, Sp, D(2), cost, Leq, Sp, n, Comma, Quad, Sp,
            Abs(u), Plus, Abs(v), Eq, cost, Comma, RowBreak,
            Amp, cost, Eq, Min, Sp, OpenBrace, Abs(a), Plus, Abs(b), Mid, Sp,
            p, a, Plus, q, b, Eq, D(1), CloseBrace, Comma, RowBreak,
            Amp, cost, Eq, LeastMetric(MaxPair(Norm(Seq(p, x)), Norm(Seq(q, x)))), Comma, RowBreak,
            Amp, w, Eq, Phase(height), Neq, Sp, D(0), Comma, Quad, Sp, Norm(w), Eq, height, Comma, Quad, Sp,
            Norm(Seq(p, w)), Eq, Norm(Seq(q, w)), Eq, reading,
            End, Grp(F.Id("aligned"))));
    }

    private static Formula TripleStatement()
    {
        var a = F.Id("a"); var b = F.Id("b"); var c = F.Id("c");
        var x = F.Id("x"); var w = F.Id("w");
        var fifth = Ratio(D(1), D(5));
        var lift = Ratio(D(2), D(5));
        return Disp(Seq(Begin, Grp(F.Id("aligned")),
            Amp, D(2), Eq, LeastMetric(
                MaxPair(Norm(Seq(D(3), x)), MaxPair(Norm(Seq(D(5), x)), Norm(Seq(D(7), x))))),
            Comma, RowBreak,
            Amp, D(3), Eq, Min, Sp, OpenBrace, Abs(a), Plus, Abs(b), Plus, Abs(c), Mid, Sp,
            D(3), a, Plus, D(5), b, Plus, D(7), c, Eq, D(1), CloseBrace, Comma, RowBreak,
            Amp, w, Eq, Phase(lift), Neq, Sp, D(0), Comma, Quad, Sp, Norm(w), Eq, lift, Comma, Quad, Sp,
            Norm(Seq(D(3), w)), Eq, fifth, Comma, Quad, Sp, Norm(Seq(D(5), w)), Eq, D(0), Comma, Quad, Sp,
            Norm(Seq(D(7), w)), Eq, fifth,
            End, Grp(F.Id("aligned"))));
    }
}
