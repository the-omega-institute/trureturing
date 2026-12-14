using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class ConsecutiveOddPhaseReadoutDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three consecutive odd windings have sharp metric recovery factor m and minimum integer row cost equal to the smallest odd integer at least m.",
        H("Sharp phase recovery from three consecutive odd windings"),
        Blocks(
            Paragraph(Text(
                "Write T for the unit additive circle ℝ/ℤ, [r] for the phase represented by a real lift r, "
                + "and ‖x‖ for the distance of a phase from zero in turns.")),
            Entry("readout-norm", "readoutNorm", "Maximum observed norm", ReadoutStatement(),
                "D(m,x) is the largest of the three circle norms. The multiplier 2m − 1 uses natural subtraction, "
                + "which agrees with integer subtraction for every positive index.",
                DescribeRole.Definition),
            Entry("extremal-phase-readings", "extremal_phase_readings",
                "Readings at the extremal phase", WitnessStatement(),
                "At the displayed lift the three real readings differ from the integers m − 1, m, m + 1 "
                + "by 1/(2m + 1), zero, and −1/(2m + 1), respectively. The lift and all residuals lie "
                + "within a half turn of zero."),
            Entry("phase-eq-iff-of-two-le", "phase_eq_iff_of_two_le",
                "Equality phases for indices at least two", PhaseEqualityStatement(),
                "For a positive shortest radius r below a half turn, three errors of size at most r/m force "
                + "the rounded integers into arithmetic progression because their integer second difference "
                + "has magnitude less than one. The common difference must be one. The outer errors then "
                + "force r at least m/(2m + 1), and comparison with the middle error forces equality at that "
                + "radius. The left reading has norm one half at a half-turn input, giving a strict bound there."),
            Entry("unit-winding-phase-eq-iff", "unit_winding_phase_eq_iff",
                "Equality radii with the unit winding", UnitEqualityStatement(),
                "The first reading is the input phase. Both remaining norms must be at most the input radius. "
                + "In the half-turn interval, intersecting the nearest-integer intervals for the third and fifth "
                + "windings gives the displayed radii, including both endpoints of the closed interval."),
            Entry("sharp-inverse-factor", "sharp_inverse_factor",
                "Least global metric factor", SharpStatement(),
                "The minimum ranges over all nonnegative real factors valid at every circle phase. For indices "
                + "at least two, the rounded-lift argument excludes a smaller observed norm at any positive radius. "
                + "For index one, the first winding gives the bound directly. The nonzero phase above attains it."),
            Entry("odd-minimizing-row", "odd_minimizing_row",
                "Unique minimum row for an odd index", RowClassification(false),
                "For an integer row, put S = u + v + w and T = w − u. The row equation is (2m + 1)S + 2T = 1. "
                + "The cost bounds |T| and the equation makes S odd. With cost m and m odd, the only possibility "
                + "is S = 1 and T = −m. The cost then forces the middle coefficient to vanish."),
            Entry("even-minimizing-rows", "even_minimizing_rows",
                "Three minimum rows for a positive even index", RowClassification(true),
                "With cost m + 1, the only possibilities are S = 1 and T = −m, or S = −1 and T = m + 1. "
                + "In the first case the absolute row sum and the sum equation leave the two rows with middle "
                + "coefficient of magnitude one. In the second case they force the middle coefficient to vanish."),
            Entry("minimum-integer-row-cost", "minimum_integer_row_cost",
                "Least integer reconstruction cost", MinimumRowStatement(),
                "The weighted row sum is one. Since all windings are odd, the row cost is odd. The bound on "
                + "|w − u| in terms of the cost and the sum equation exclude costs below m. The displayed "
                + "rows attain the least odd cost at least m in both parities."))));

    private static DocumentBlock Entry(string id, string name, string title, Formula statement, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + name), H(title),
            StatementSource.FromAuthor(statement), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Circle => F.Id("T");
    private static Formula All(Formula variables, Formula type, Formula body) =>
        Seq(Forall, Sp, variables, Sp, InMacro, Sp, type, Comma, Sp, body);
    private static Formula List(Formula a, Formula b, Formula c) => Seq(a, Comma, Sp, b, Comma, Sp, c);
    private static Formula Triple(Formula a, Formula b, Formula c) => Seq(Open, List(a, b, c), Close);
    private static Formula Norm(Formula value) => Seq(Vert, Sp, value, Sp, Vert, Sp);
    private static Formula Abs(Formula value) => Seq(Lvert, Sp, value, Sp, Rvert, Sp);
    private static Formula Ratio(Formula num, Formula den) => Seq(Frac, Grp(num), Grp(den));
    private static Formula Phase(Formula lift) => Seq(OpenBracket, lift, CloseBracket);
    private static Formula Observed(Formula m, Formula x) => Seq(F.Id("D"), Open, m, Comma, Sp, x, Close);
    private static Formula Index(Formula m) => Seq(D(2), m, Plus, D(1));
    private static Formula Reading(Formula multiplier, Formula x) =>
        Norm(Seq(Open, multiplier, Close, x));
    private static Formula LeftMultiplier(Formula m) => Seq(D(2), m, Minus, D(1));
    private static Formula RightMultiplier(Formula m) => Seq(D(2), m, Plus, D(3));

    private static Formula ReadoutStatement()
    {
        var m = F.Id("m"); var x = F.Id("x");
        return Disp(All(m, Naturals, All(x, Circle,
            Seq(Observed(m, x), Eq, Max, Open,
                List(Reading(LeftMultiplier(m), x), Reading(Index(m), x), Reading(RightMultiplier(m), x)), Close))));
    }

    private static Formula WitnessStatement()
    {
        var m = F.Id("m"); var x = F.Id("x");
        var lift = Ratio(m, Index(m));
        var error = Ratio(D(1), Index(m));
        return Disp(Seq(Begin, Grp(F.Id("aligned")),
            Amp, Forall, Sp, m, Sp, InMacro, Sp, Naturals, Comma, Sp, D(0), Lt, m, Sp, Rightarrow, Sp,
            Forall, Sp, x, Sp, InMacro, Sp, Circle, Comma, Sp, x, Eq, Phase(lift), Sp, Rightarrow, RowBreak,
            Amp, Quad, Sp, x, Neq, Sp, D(0), Sp, Land, Sp, Norm(x), Eq, lift, Sp, Land, Sp, RowBreak,
            Amp, Quad, Sp, Triple(Reading(LeftMultiplier(m), x), Reading(Index(m), x), Reading(RightMultiplier(m), x)),
            Eq, Triple(error, D(0), error), End, Grp(F.Id("aligned"))));
    }

    private static Formula PhaseEqualityStatement()
    {
        var m = F.Id("m"); var x = F.Id("x");
        var phase = Phase(Ratio(m, Index(m)));
        return Disp(Seq(Begin, Grp(F.Id("aligned")),
            Amp, Forall, Sp, m, Sp, InMacro, Sp, Naturals, Comma, Sp, D(2), Leq, Sp, m,
            Sp, Rightarrow, Sp, Forall, Sp, x, Sp, InMacro, Sp, Circle, Comma, RowBreak,
            Amp, Quad, Sp, Norm(x), Eq, m, Observed(m, x), Sp, Leftrightarrow, Sp,
            x, Eq, D(0), Sp, Lor, Sp, x, Eq, phase, Sp, Lor, Sp, x, Eq, Minus, phase,
            End, Grp(F.Id("aligned"))));
    }

    private static Formula UnitEqualityStatement()
    {
        var x = F.Id("x");
        return Disp(All(x, Circle, Seq(Norm(x), Eq, Observed(D(1), x), Sp, Leftrightarrow, Sp,
            Norm(x), Eq, D(0), Sp, Lor, Sp, Norm(x), Eq, Ratio(D(1), D(4)), Sp, Lor, Sp,
            Norm(x), Sp, InMacro, Sp, OpenBracket, Ratio(D(1), D(3)), Comma, Ratio(D(1), D(2)), CloseBracket)));
    }

    private static Formula SharpStatement()
    {
        var m = F.Id("m"); var x = F.Id("x"); var c = F.Id("C");
        return Disp(All(m, Naturals, Seq(D(0), Lt, m, Sp, Rightarrow, Sp, m, Eq, Min, Sp,
            OpenBrace, c, Sp, InMacro, Sp, Reals, Sp, Mid, Sp, D(0), Leq, Sp, c, Sp, Land, Sp,
            All(x, Circle, Seq(Norm(x), Leq, Sp, c, Observed(m, x))), CloseBrace)));
    }

    private static Formula Cost(Formula u, Formula v, Formula w) => Seq(Abs(u), Plus, Abs(v), Plus, Abs(w));
    private static Formula Row(Formula m, Formula u, Formula v, Formula w) =>
        Seq(Open, LeftMultiplier(m), Close, u, Plus, Open, Index(m), Close, v, Plus,
            Open, RightMultiplier(m), Close, w, Eq, D(1));

    private static Formula RowClassification(bool even)
    {
        var h = F.Id("h"); var u = F.Id("u"); var v = F.Id("v"); var w = F.Id("w");
        var triple = Triple(u, v, w);
        var rowCondition = Seq(Row(even ? Seq(Open, D(2), h, Close) : Seq(Open, Index(h), Close), u, v, w),
            Sp, Land, Sp, Cost(u, v, w), Eq, Index(h));
        var rows = even
            ? Seq(triple, Eq, Triple(h, D(1), Seq(Minus, h)),
                Sp, Lor, Sp, triple, Eq, Triple(Seq(h, Plus, D(1)), Seq(Minus, D(1)), Seq(D(1), Minus, h)),
                Sp, Lor, Sp, triple, Eq, Triple(Seq(Minus, h, Minus, D(1)), D(0), h))
            : Seq(triple, Eq, Triple(Seq(h, Plus, D(1)), D(0), Seq(Minus, h)));
        var coefficients = Seq(Forall, Sp, List(u, v, w), Sp, InMacro, Sp, Integers, Comma);
        var domain = even ? Seq(D(0), Lt, h, Sp, Rightarrow, Sp, coefficients) : coefficients;
        return Disp(Seq(Begin, Grp(F.Id("aligned")),
            Amp, Forall, Sp, h, Sp, InMacro, Sp, Naturals, Comma, Sp, domain, RowBreak,
            Amp, Quad, Sp, rowCondition, RowBreak, Amp, Quad, Sp, Leftrightarrow, Sp, rows,
            End, Grp(F.Id("aligned"))));
    }

    private static Formula MinimumRowStatement()
    {
        var m = F.Id("m"); var u = F.Id("u"); var v = F.Id("v"); var w = F.Id("w");
        var floor = Seq(Lfloor, Sp, Ratio(m, D(2)), Rfloor, Sp);
        return Disp(All(m, Naturals, Seq(D(0), Lt, m, Sp, Rightarrow, Sp,
            D(2), floor, Plus, D(1), Eq, Min, Sp, OpenBrace, Cost(u, v, w), Sp, Mid, Sp,
            List(u, v, w), Sp, InMacro, Sp, Integers, Comma, Sp, Row(m, u, v, w), CloseBrace)));
    }
}
