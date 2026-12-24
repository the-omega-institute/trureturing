using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class OddClassBoundaryFillDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polycubes/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A threshold family with two inclusion-minimal winning sets admits exact odd-radius scores for the full grid and for single class boundaries.",
        H("Odd-Radius Class-Boundary Probes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("odd-class-boundary-fill"),
                DeclarationHandle.Create(Module + "OddClassBoundaryFill.odd_rectangle_cutoffs"),
                H("Exact odd-radius scores for two minimal winning sets"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a wall-free rectangle with natural margins L and R, k bilateral axes, and prescribed nearest distance D. "
                        + "Let e be any numbering of the bilateral axes and h a natural number. The odd radius r is 2h+1. "
                        + "Write w(i) for the absolute margin gap on axis e(i) and H for twice D minus the base capacity. "
                        + "The threshold condition says that a numbered positive set S satisfies twice its gap sum minus the total gap sum at least H "
                        + "exactly when it contains A or B. TwoMinimal means this condition holds for every S, with A and B incomparable by inclusion "
                        + "and the exclusive size of A at most the exclusive size of B. The displayed premises use A not contained in B and the size comparison, which imply the other noncontainment.")),
                    Paragraph(Text(
                        "Let p and q be the exclusive sizes of A and B. Write c for the size of their intersection and z for the number of axes outside their union. "
                        + "Set K equal to cr minus z. The full-grid value P is the maximum, over original probes at radius r, of the minimum feasible-sign dot product M(t). "
                        + "Cut(a,t) means that a is an integer threshold and t is an original probe whose aligned coordinate on each axis is r if its gap is at least a and one otherwise. "
                        + "A cutoff retains equal-gap axes together. The quantified upper bound and equality witness give the cutoff optimum V.")),
                    Paragraph(Text(
                        "The threshold admits the positive set A, giving reachability. Its empty positive set is infeasible. On the smaller-margin orientation each bilateral axis contributes at least one, so the prescribed distance D exceeds k. A one-axis exchange between exclusive sets would give opposite strict weight comparisons if both exclusive sets had at least two axes. "
                        + "It follows that the smaller is a singleton. The analogous exchanges place the common block strictly above the other axes and the excluded block strictly below them. "
                        + "If q is at least two, the singleton is strictly heavier than every member of the larger exclusive block.")),
                    Paragraph(Text(
                        "The existing ordered-probe result supplies a nonnegative maximizer on the full grid. There, the minimum score over feasible signs is the smaller score of A and B. "
                        + "This is the common coordinate sum minus the excluded sum and the absolute difference of the two exclusive sums. "
                        + "The bounds on each sum and the parity of an odd-coordinate sum give the full-grid penalty. "
                        + "A maximizing probe puts common axes at r, excluded axes and the larger exclusive block at one, and the singleton at the largest odd level at most both r and q. The proof lifts these coordinates to actual grid indices.")),
                    Paragraph(Text(
                        "For a cutoff, the exclusive imbalance is at least q minus one if both exclusive blocks stay at one, or if any larger-block axis joins the singleton at r. "
                        + "Raising only the singleton gives the other possible minimizing penalty, the absolute value of q minus r. "
                        + "Strict block separation makes both minimizing patterns legal whenever needed. For q equal to one, the cutoff after the common block already attains zero penalty. "
                        + "Comparing the two attained formulas gives the stated threshold."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Module + "OrderedFillProbe")),
         DocumentEdge.Dependency.Create(GidRef.Create(Module + "FillTimePeriodicity"))]));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Statement()
    {
        var r = F.Id("r");
        var p = F.Id("p");
        var q = F.Id("q");
        var a = F.Id("a");
        var t = F.Id("t");
        var baseline = F.Id("K");
        var full = Apply("P", r);
        var cut = F.Id("V");
        var probe = Apply("M", t);
        var qMinusOne = Seq(q, Minus, D(1));
        var qMinusRadius = Seq(q, Minus, r);
        var parity = Apply("mod", qMinusOne, D(2));

        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, F.Id("d"), Comma, Sp, F.Id("k"), Comma, Sp, F.Id("L"), Comma, Sp,
                F.Id("R"), Comma, Sp, F.Id("D"), Comma, Sp, F.Id("h"), Comma, Sp, F.Id("e"), Comma, Sp,
                F.Id("A"), Comma, Sp, F.Id("B"), Comma),
            Seq(Apply("TwoMinimal", F.Id("A"), F.Id("B")), Sp, Rightarrow),
            Seq(F.Id("k"), Sp, Lt, Sp, F.Id("D"), Sp, Land, Sp, Apply("Reachable", F.Id("D")), Sp, Land, Sp,
                p, Sp, Eq, Sp, D(1), Sp, Land, Sp, full, Sp, Eq, Sp,
                baseline, Minus, Apply("max", qMinusRadius, parity)),
            Seq(Land, Sp, cut, Sp, Eq, Sp, baseline, Minus,
                Apply("min", qMinusOne, Seq(Lvert, Sp, qMinusRadius, Sp, Rvert))),
            Seq(Land, Sp, Open, Forall, Sp, a, Comma, Sp, t, Comma, Sp,
                Apply("Cut", a, t), Sp, Rightarrow, Sp, probe, Sp, Le, Sp, cut, Close),
            Seq(Land, Sp, Open, Exists, Sp, a, Comma, Sp, t, Comma, Sp,
                Apply("Cut", a, t), Sp, Land, Sp, probe, Sp, Eq, Sp, cut, Close),
            Seq(Land, Sp, Open, cut, Sp, Eq, Sp, full, Sp, Leftrightarrow, Sp, q, Sp, Le, Sp, D(2),
                Sp, Lor, Sp, r, Sp, Le, Sp, q, Plus, parity, Close)
        ]));
    }
}
