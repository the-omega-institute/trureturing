using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class EffectiveFillPeriodDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of bilateral axes determines a sufficient period and stabilization width.",
        H("An Explicit Stabilization Width for Cooperative Fill Time"),
        Blocks(
            Describe.Lean(
            DescribeId.Create("polycube-effective-fill-period"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Polycubes/EffectiveFillPeriod.effective_optimal_fill_period"),
            H("A dimension-only bound for the recurrence"),
            StatementSource.FromAuthor(Recurrence()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix the coarse margins and a reachable nearest distance D at least the number k of bilateral axes. "
                    + "Let M be the least common multiple of the positive integers through (k+1) factorial. "
                    + "Set q=2M and K=3kM+1. Here Q is the convex hull of the feasible signs, "
                    + "v minimizes the L1 norm on Q, and Rate(D,k,v)=D-k/2+NormOne(v)/2. "
                    + "At every positive width, N is attained by an admissible whole-block source configuration "
                    + "and is a lower bound on all such full-target ticks.")),
                Paragraph(Text(
                    "At each vertex of the score polytope, select k+1 linearly independent active rows. "
                    + "The rows are integral with entries of magnitude at most one. The determinant bound "
                    + "therefore places every vertex on the grid with denominator M. "
                    + "The score gap of every nonmaximizing vertex is at least 1/M.")),
                Paragraph(Text(
                    "For the step from width w to w+q, start with an optimal lattice probe at radius w-1+q. "
                    + "Its score deficit is at most k. A scaled convex combination of affinely independent vertices "
                    + "represents the probe with total weight w-1+q and at most kM weight on nonmaximizing vertices. "
                    + "At most k+1 of the vertices maximize the score because they lie in a k-dimensional hyperplane. "
                    + "At w≥K, their total weight is at least (k+1)q, so one has weight at least q. "
                    + "Subtract its q-fold vector. The remaining combination satisfies the constraints at radius "
                    + "w-1, and each subtracted coordinate is an even integer. "
                    + "The forward translation and this predecessor give equality in the score recurrence. "
                    + "The least tick inherits the recurrence through the finite timing criterion."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("polycube-certified-fill-period"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Polycubes/EffectiveFillPeriod.optimal_fill_period_of_even_optimal_probe"),
                H("The same onset for an even integral optimal-probe step"),
                StatementSource.FromAuthor(Recurrence(certified: true)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Keep the fixed margins, reachable D at least k and K=3kM+1 from the preceding theorem. "
                        + "Let A consist of the reversed feasible signs. An optimal score vector x satisfies "
                        + "the score polytope constraints: absolute probe coordinates at most one, absolute score at most k, "
                        + "and score at most each sign dot product. Its score x(none) is maximal on this polytope. "
                        + "Call a positive even step p certified by x when every p times probe coordinate is an even integer. "
                        + "The same least tick and convex rate then give the forward inequality for all positive widths "
                        + "and equality from K with p in place of q.")),
                    Paragraph(Text(
                        "Scaling x by p yields a parity-grid probe. The minimum over the sign rows equals p times "
                        + "the continuous optimum, and this minimum is an even integer. Translating probes gives "
                        + "monotonicity of the score after subtracting its linear rate. Starting at radius at least K-1, "
                        + "the known q recurrence returns this correction to its original value after p q. "
                        + "The p steps in between must preserve it. The exact timing criterion transfers the result."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Recurrence(bool certified = false)
    {
        var l = F.Id("L");
        var r = F.Id("R");
        var k = F.Id("k");
        var d = F.Id("D");
        var q = F.Id(certified ? "p" : "q");
        var w = F.Id("w");
        var v = F.Id("v");
        var n = F.Id("N");
        var hull = F.Id("Q");
        var onset = F.Id("K");
        var rate = Apply("Rate", d, k, v);
        var tick = new Formula.Apply(n, [w]);
        var next = new Formula.Apply(n, [Seq(w, Plus, q)]);
        var premises = Seq(k, Sp, Le, Sp, d, Sp, Land, Sp, Apply("FeasibleNonempty", l, r, d));
        var positiveEven = Seq(D(0), Sp, Lt, Sp, q, Sp, Land, Sp, Apply("Even", q));
        var first = certified
            ? Seq(premises, Sp, Land, Sp, positiveEven, Sp, Land, Sp,
                Apply("OptimalScoreProbe", l, r, d, F.Id("x")), Sp, Land, Sp, Apply("EvenIntegralProbe", q, F.Id("x")), Sp, Rightarrow)
            : Seq(premises, Sp, Rightarrow, Sp, positiveEven, Sp, Land);
        return Disp(new Formula.Aligned([
            first,
            Seq(Exists, Sp, v, Sp, InMacro, Sp, hull, Comma, Sp, Apply("MinimizesNormOne", v, hull), Sp, Land),
            Seq(Exists, Sp, n, Comma, Sp, Apply("LeastFeasibleTicks", l, r, d, n), Sp, Land),
            Seq(Open, Forall, Sp, w, Comma, Sp, D(0), Sp, Lt, Sp, w, Sp, Rightarrow, Sp,
                tick, Plus, q, rate, Sp, Le, Sp, next, Close, Sp, Land),
            Seq(Forall, Sp, w, Comma, Sp, onset, Sp, Le, Sp, w, Sp,
                Rightarrow, Sp, next, Eq, tick, Plus, q, rate),
        ]));
    }
}
