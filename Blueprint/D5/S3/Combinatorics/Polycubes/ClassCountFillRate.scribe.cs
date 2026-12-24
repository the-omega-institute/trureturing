using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ClassCountFillRateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polycubes/ClassCountFillRate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Convex combinations of gap-class counts preserve the least L1 norm of the feasible direction hull.",
        H("Convex Class Counts for Rectangular Fill"),
        Blocks(
            Paragraph(Text(
                "Let L and R be the margins, let D be the nearest distance, and let k count the bilateral axes. "
                    + "AxisNumbering is the bijection from Fin(k) to the bilateral axes, and ClassNumbering is the bijection from class-position pairs to Fin(k). "
                    + "The n classes have sizes m and gaps g. The height H is twice D minus the base capacity. "
                    + "RequiredCapacity is the maximum of zero and the ceiling of half the sum of H and the total gap "
                    + "weight across the bilateral axes.")),
            Describe.Lean(
                DescribeId.Create("class-count-fill-hull"),
                DeclarationHandle.Create(Module + "classCountHull"),
                H("Convex hull of feasible counts"),
                StatementSource.FromAuthor(CountHull()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Counts(m,g,H) consists of natural class counts, viewed in real coordinates. "
                        + "Each count lies between zero and its class size, and the sum of its products "
                        + "with the corresponding gaps reaches RequiredCapacity. The convex hull includes "
                        + "all real mean count vectors obtained by mixing these feasible counts."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("class-count-fill-projection-lift"),
                DeclarationHandle.Create(Module + "rectangle_count_hull"),
                H("Projection and norm-attaining lift"),
                StatementSource.FromAuthor(HullBridge()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "PositiveSizes requires every class to be nonempty. MatchingGaps requires the "
                            + "axis at e(beta(j,i)) to have marginGap equal to g(j) for every class j and position i. "
                            + "Q is the convex hull of the original feasible direction vectors. C is the class count hull "
                            + "with the same margins and distance. The aligned coordinate A(x,j,i) is the original "
                            + "coordinate at e(beta(j,i)) multiplied by one when the right margin is at least the "
                            + "left margin and by minus one otherwise.")),
                    Paragraph(Text(
                        "Totals means that the sum of A(x,j,i) over i equals 2q(j) minus m(j) for every j. "
                            + "Uniform means that every A(x,j,i) equals that same total divided by m(j). "
                            + "ClassCost is the sum over j of the absolute values of these totals. "
                            + "NormOne is the sum of absolute values over the original axis coordinates.")),
                    Paragraph(Text(
                        "The original directions are carried to the aligned threshold signs by alignedSigns_mem "
                            + "and back by exists_originalSign in OrderedFillProbe. The weighted threshold "
                            + "depends on a sign vector only through its class totals. "
                            + "Every feasible integer count has a sign realization by assigning its positives to "
                            + "an initial segment of each class. Linear projection commutes with convex hull, as does "
                            + "the affine change between totals and mean counts. The triangle inequality gives contraction. "
                            + "Conversely, average independently over the permutations within each class. The average "
                            + "stays in the feasible hull, preserves the totals and makes every class uniform. "
                            + "Uniform coordinates give equality in the triangle inequality. The result includes classes with gap zero. "
                            + "The empty family corresponds to an empty bilateral-axis carrier by the class-position bijection. "
                            + "The proof uses the orbit averaging principle in "
                            + "[Boyd and Vandenberghe, Exercise 4.4](https://web.stanford.edu/~boyd/cvxbook/)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("class-count-fill-rate"),
                DeclarationHandle.Create(Module + "compressed_fill_rate"),
                H("Exact asymptotic fill rate from class counts"),
                StatementSource.FromAuthor(Rate()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "FeasibleNonempty is reachability by an original direction. Classes asserts strictly increasing gaps, "
                        + "positive sizes and MatchingGaps. The proof sorts by margin gap internally, then returns the "
                        + "class-position bijection in the supplied numbering. "
                        + "The classes come from MultiGapFill.multi_gap_fill. The projection and lift identify the two "
                        + "attained minima in rectangle_count_hull and ConvexFillRate.optimal_fill_rate, so either hull gives the "
                        + "same limit. LeastTicks means that for every positive width the tick is attainable and "
                        + "at most every attainable tick. The limit is the nearest distance minus half the bilateral "
                        + "axis count plus half the class minimum. NormalizedTimingTendsTo means N(w)/w "
                        + "converges to that rate as w tends to infinity."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Polycubes/ConvexFillRate")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Polycubes/OrderedFillProbe"))]));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Bind(Formula variable, Formula type) =>
        Seq(Open, variable, Sp, Colon, Sp, type, Close);

    private static Formula MapsFromFin(Formula size) =>
        Seq(Apply("Fin", size), Sp, Rightarrow, Sp, Naturals);

    private static Formula CountHull()
    {
        var m = F.Id("m");
        var g = F.Id("g");
        var h = F.Id("H");
        var n = F.Id("n");
        return Disp(Seq(Forall, Sp, Bind(n, Naturals), Sp,
            Bind(Seq(m, Comma, Sp, g), MapsFromFin(n)), Sp, Bind(h, Integers), Comma, Sp,
            Apply("ClassCountHull", m, g, h), Sp, Eq, Sp, Apply("ConvexHull", Apply("Counts", m, g, h))));
    }

    private static Formula HullBridge()
    {
        var e = F.Id("e");
        var b = F.Id("beta");
        var l = F.Id("L");
        var r = F.Id("R");
        var m = F.Id("m");
        var g = F.Id("g");
        var d = F.Id("D");
        var dimension = F.Id("d");
        var axisCount = F.Id("k");
        var n = F.Id("n");
        var x = F.Id("x");
        var q = F.Id("q");
        var c = Apply("C", l, r, d, m, g);
        var hull = Apply("Q", l, r, d);
        var cost = Apply("ClassCost", m, q);
        var norm = Apply("NormOne", x);
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, Bind(Seq(dimension, Comma, Sp, axisCount, Comma, Sp, n), Naturals), Sp,
                Bind(Seq(l, Comma, Sp, r), MapsFromFin(dimension)), Sp,
                Bind(Seq(m, Comma, Sp, g), MapsFromFin(n)), Sp, Bind(d, Naturals), Comma, Sp),
            Seq(Forall, Sp, Bind(e, Apply("AxisNumbering", l, r, axisCount)), Sp,
                Bind(b, Apply("ClassNumbering", m, axisCount)), Comma, Sp),
            Seq(Apply("PositiveSizes", m), Sp, Land, Sp, Apply("MatchingGaps", l, r, e, b, g),
                Sp, Rightarrow, Sp),
            Seq(Open, Forall, Sp, x, Sp, InMacro, Sp, hull, Comma, Sp,
                Exists, Sp, q, Sp, InMacro, Sp, c, Comma, Sp,
                Apply("Totals", x, q, l, r, e, b, m), Sp, Land, Sp, cost, Sp, Le, Sp, norm, Close),
            Seq(Land, Sp, Open, Forall, Sp, q, Sp, InMacro, Sp, c, Comma, Sp,
                Exists, Sp, x, Sp, InMacro, Sp, hull, Comma, Sp,
                Apply("Uniform", x, q, l, r, e, b, m), Sp, Land, Sp, norm, Sp, Eq, Sp, cost, Close)
        ]));
    }

    private static Formula Rate()
    {
        var e = F.Id("e");
        var b = F.Id("beta");
        var l = F.Id("L");
        var r = F.Id("R");
        var m = F.Id("m");
        var g = F.Id("g");
        var d = F.Id("D");
        var dimension = F.Id("d");
        var axisCount = F.Id("k");
        var k = Apply("BilateralCount", l, r);
        var q = F.Id("q");
        var p = F.Id("p");
        var n = F.Id("n");
        var ticks = F.Id("N");
        var c = Apply("C", l, r, d, m, g);
        var cost = Apply("ClassCost", m, q);
        var rho = Seq(d, Sp, Minus, Sp, new Formula.Fraction(k, D(2)), Sp, Plus, Sp,
            new Formula.Fraction(cost, D(2)));
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, Bind(Seq(dimension, Comma, Sp, axisCount), Naturals), Sp,
                Bind(Seq(l, Comma, Sp, r), MapsFromFin(dimension)), Sp, Bind(d, Naturals), Sp,
                Bind(e, Apply("AxisNumbering", l, r, axisCount)), Comma, Sp),
            Seq(k, Sp, Le, Sp, d,
                Sp, Land, Sp, Apply("FeasibleNonempty", l, r, d), Sp, Rightarrow),
            Seq(Exists, Sp, n, Comma, Sp, m, Comma, Sp, g, Comma, Sp, b, Comma, Sp,
                Apply("Classes", n, m, g, l, r, e, b), Sp, Land, Sp, Exists, Sp, q, Sp, InMacro, Sp, c, Comma),
            Seq(Open, Forall, Sp, p, Sp, InMacro, Sp, c, Comma, Sp, cost, Sp, Le, Sp,
                Apply("ClassCost", m, p), Close, Sp, Land, Sp, Exists, Sp, ticks, Comma, Sp,
                Apply("LeastTicks", ticks, l, r, d), Sp, Land, Sp,
                Apply("NormalizedTimingTendsTo", ticks, rho))
        ]));
    }
}
