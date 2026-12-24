using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ConvexFillRateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/ConvexFillRate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The convex hull of feasible sign directions determines the large-width full-block timing rate.",
        H("Convex Separation and Optimal Cooperative Fill Time"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("polycube-convex-fill-origin"),
                DeclarationHandle.Create(Prefix + "complementary_iff_origin"),
                H("The origin criterion for the margin-threshold family"),
                StatementSource.FromAuthor(OriginCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The finite feasible sign vectors live on the axes with two positive margins. Their convex hull "
                        + "contains zero precisely when a direction and its reversal both have capacity at least D. "
                        + "A complementary pair gives the midpoint zero. When none exists, the difference R-L between "
                        + "right and left margins gives a linear functional at least one on each feasible sign. "
                        + "It separates the convex hull from zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("polycube-convex-fill-rate"),
                DeclarationHandle.Create(Prefix + "optimal_fill_rate"),
                H("Uniform finite-width bounds and the normalized fill-time limit"),
                StatementSource.FromAuthor(OptimalRate()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix left and right margins and let k count the bilateral axes. Let D be the nearest coarse distance. "
                            + "The finite timing criterion assigns at least one coarse-distance unit to each bilateral axis, requiring D at least k. "
                            + "With two bilateral axes of unit margins, D=1 and w=4, the optimal tick is 2, while the convex estimate would give an upper bound of 1. "
                            + "The feasible sign family must be nonempty. Otherwise neither a source configuration at distance D nor a minimum-norm point exists. "
                            + "Call its convex hull Q. "
                            + "For v in Q of minimum L1 norm, write delta for its norm and rho for D-k/2+delta/2. "
                            + "One such v supplies the same delta at every width. A complementary pair exists exactly when delta is zero.")),
                    Paragraph(Text(
                        "For each positive integer block width w, N(w) is the least tick at which some admissible whole-source "
                            + "configuration has fully filled the target in the wall-free rectangular model. This tick lies between "
                            + "w rho-delta/2 and w rho+(k-delta)/2. Its ratio to w converges to rho.")),
                    Paragraph(Text(
                        "For positive delta, use geometric Hahn-Banach separation of Q from the open L1 ball of radius delta. The dual functional "
                            + "has each coefficient bounded by one and evaluates to at least delta throughout Q. At delta zero use the zero functional. A scaled negative "
                            + "functional rounds into the centered width-w grid with error at most one per coordinate. The resulting "
                            + "support estimate loses at most k in twice the savings. In the other direction the minimizing point v "
                            + "gives a sufficient support bound on every grid probe. Apply the exact finite timing criterion."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula OriginCriterion()
    {
        var l = F.Id("L");
        var r = F.Id("R");
        var d = F.Id("D");
        return Disp(Seq(Apply("Complementary", l, r, d), Sp, Leftrightarrow, Sp,
            D(0), Sp, InMacro, Sp, Apply("ConvexHull", l, r, d)));
    }

    private static Formula OptimalRate()
    {
        var l = F.Id("L");
        var r = F.Id("R");
        var k = F.Id("k");
        var d = F.Id("D");
        var w = F.Id("w");
        var v = F.Id("v");
        var n = F.Id("N");
        var q = F.Id("Q");
        var delta = Apply("NormOne", v);
        var rho = Apply("Rate", d, k, v);
        var tick = new Formula.Apply(n, [w]);
        return Disp(new Formula.Aligned([
            Seq(k, Sp, Le, Sp, d, Sp, Land, Sp, Apply("FeasibleNonempty", l, r, d), Sp, Rightarrow, Sp,
                Exists, Sp, v, Sp, InMacro, Sp, q, Comma, Sp, Apply("MinimizesNormOne", v, q), Sp, Land),
            Seq(Open, Apply("Complementary", l, r, d), Sp, Leftrightarrow, Sp, delta, Eq, D(0), Close,
                Sp, Land, Sp, Exists, Sp, n, Comma, Sp, Apply("LeastFeasibleTicks", l, r, d, n), Sp, Land),
            Seq(Open, Forall, Sp, w, Comma, Sp, D(0), Sp, Lt, Sp, w, Sp, Rightarrow, Sp,
                w, rho, Sp, Minus, Sp, new Formula.Fraction(delta, D(2)), Sp, Le, Sp, tick, Sp, Le, Sp,
                w, rho, Sp, Plus, Sp, new Formula.Fraction(Seq(k, Sp, Minus, Sp, delta), D(2)), Close, Sp, Land),
            Seq(Apply("NormalizedTimingTendsTo", n, rho)),
        ]));
    }
}
