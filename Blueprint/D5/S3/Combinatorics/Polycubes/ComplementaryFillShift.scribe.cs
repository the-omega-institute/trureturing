using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ComplementaryFillShiftDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The best odd lattice probe determines the first affine width for a complementary direction family.",
        H("Complementary Directions and the Least Fill-Time Shift"),
        Blocks(Describe.Lean(
            DescribeId.Create("complementary-fill-shift-classifier"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Polycubes/ComplementaryFillShift.complementary_fill_shift_classifier"),
            H("The odd-probe criterion for the least shift and its onset"),
            StatementSource.FromAuthor(Classifier()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix coarse margins L and U in the rectangular, wall-free Manhattan model. Let I be the "
                    + "bilateral axes, k their number, and D the reachable nearest coarse distance, with k at most D. "
                    + "The feasible sign family A consists of the restrictions to I of the vectors with entries "
                    + "minus one for true directions and plus one for false directions. Assume some feasible "
                    + "Boolean direction and its bitwise complement are both feasible.")),
                Paragraph(Text(
                    "LeastFeasibleTicks means that at every positive width the tick N is attained and at most "
                    + "every attainable tick. G(r) is the maximum, over centered probes in the radius-r box, "
                    + "of the minimum dot product with the signs in A. Each probe coordinate is 2t minus r "
                    + "for an integer t between zero and r. At a maximizing probe the minimum is attained "
                    + "by a feasible direction. Its integral savings give the parity needed to turn the "
                    + "timing inequality into equality for twice the least tick.")),
                Paragraph(Text(
                    "The pair bounds every probe score above by zero. Zero itself is a probe at even radii. "
                    + "Odd boxes are nested on the odd lattice, so their integer maxima increase to a largest "
                    + "value. That value is zero exactly when an all-odd integer probe satisfies every sign "
                    + "inequality. The first odd radius R attaining the largest value gives the first "
                    + "width for a two-step recurrence. If R is greater than one, width R minus one still "
                    + "has the previous odd-box score and fails that recurrence. The finite affine certificate "
                    + "transfers this first width to every admissible step. A one-step shift occurs exactly "
                    + "when the even and odd tail scores coincide."))),
            DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula At(Formula f, Formula x) => new Formula.Apply(f, [x]);

    private static Formula Classifier()
    {
        var l = F.Id("L");
        var u = F.Id("U");
        var d = F.Id("D");
        var k = F.Id("k");
        var axes = F.Id("I");
        var family = F.Id("A");
        var n = F.Id("N");
        var g = F.Id("G");
        var radius = F.Id("R");
        var p = F.Id("p");
        var r = F.Id("r");
        var b = F.Id("b");
        var start = F.Id("B");
        var a = F.Id("a");
        var y = F.Id("y");
        var i = F.Id("i");
        var sign = F.Id("s");
        var integers = Seq(Mathbb, Grp(F.Id("Z")));
        var dot = Seq(new Formula.Subscript(Sum, Seq(i, Sp, InMacro, Sp, axes)), Sp,
            new Formula.Subscript(sign, i), new Formula.Subscript(y, i));
        return Disp(new Formula.Aligned([
            Seq(k, Sp, Le, Sp, d, Sp, Land, Sp, Apply("ComplementaryFeasiblePair", l, u, d),
                Sp, Rightarrow),
            Seq(Apply("Nonempty", family), Sp, Land, Sp, Exists, Sp, n, Comma, Sp, radius,
                Comma, Sp, p, Comma, Sp, Open, Apply("LeastFeasibleTicks", l, u, d, n)),
            Seq(Land, Sp, Open, Forall, Sp, r, Comma, Sp, D(2), At(n, Seq(r, Plus, D(1))), Eq,
                D(2), Open, r, Plus, D(1), Close, d, Minus, k, r, Plus, At(g, r), Close),
            Seq(Land, Sp, Open, Forall, Sp, r, Comma, Sp, Apply("Even", r), Sp, Rightarrow, Sp,
                At(g, r), Eq, D(0), Close, Sp, Land, Sp, Apply("Odd", radius), Sp, Land, Sp,
                Open, p, Eq, D(1), Sp, Lor, Sp, p, Eq, D(2), Close),
            Seq(Land, Sp, Open, Forall, Sp, r, Comma, Sp, Apply("Odd", r), Sp, Rightarrow, Sp,
                At(g, r), Sp, Le, Sp, At(g, radius), Sp, Land, Sp, Open, At(g, r), Eq, At(g, radius),
                Sp, Leftrightarrow, Sp, radius, Sp, Le, Sp, r, Close, Close),
            Seq(Land, Sp, Open, p, Eq, D(1), Sp, Leftrightarrow, Sp, Exists, Sp, y, Sp, InMacro, Sp,
                new Formula.Power(integers, axes), Comma, Sp,
                Open, Forall, Sp, i, Sp, InMacro, Sp, axes, Comma, Sp,
                Apply("Odd", new Formula.Subscript(y, i)), Close, Sp, Land, Sp,
                Open, Forall, Sp, sign, Sp, InMacro, Sp, family, Comma, Sp, D(0), Sp, Le, Sp,
                dot, Close, Close),
            Seq(Land, Sp, Open, Forall, Sp, r, Comma, Sp, start, Comma, Sp, a, Comma, Sp,
                D(0), Sp, Lt, Sp, r, Sp, Land, Sp, D(0), Sp, Lt, Sp, start, Sp, Rightarrow),
            Seq(Open, Open, Forall, Sp, b, Comma, Sp, start, Sp, Le, Sp, b, Sp, Rightarrow, Sp,
                At(n, Seq(b, Plus, r)), Eq, At(n, b), Plus, a, Close, Sp, Leftrightarrow, Sp,
                Apply("Divides", p, r), Sp, Land, Sp, radius, Sp, Le, Sp, start, Sp, Land, Sp,
                D(2), a, Eq, Open, D(2), d, Minus, k, Close, r, Close, Close, Close),
        ]));
    }
}
