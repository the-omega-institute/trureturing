using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class EffectiveFillPeriodDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of bilateral axes determines a sufficient period and stabilization width.",
        H("An Explicit Stabilization Width for Cooperative Fill Time"),
        Blocks(Describe.Lean(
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
            DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Recurrence()
    {
        var l = F.Id("L");
        var r = F.Id("R");
        var k = F.Id("k");
        var d = F.Id("D");
        var q = F.Id("q");
        var w = F.Id("w");
        var v = F.Id("v");
        var n = F.Id("N");
        var hull = F.Id("Q");
        var onset = F.Id("K");
        var rate = Apply("Rate", d, k, v);
        var tick = new Formula.Apply(n, [w]);
        var next = new Formula.Apply(n, [Seq(w, Plus, q)]);
        return Disp(new Formula.Aligned([
            Seq(k, Sp, Le, Sp, d, Sp, Land, Sp, Apply("FeasibleNonempty", l, r, d), Sp, Rightarrow, Sp,
                D(0), Sp, Lt, Sp, q, Sp, Land, Sp, Apply("Even", q), Sp, Land),
            Seq(Exists, Sp, v, Sp, InMacro, Sp, hull, Comma, Sp, Apply("MinimizesNormOne", v, hull), Sp, Land),
            Seq(Exists, Sp, n, Comma, Sp, Apply("LeastFeasibleTicks", l, r, d, n), Sp, Land),
            Seq(Open, Forall, Sp, w, Comma, Sp, D(0), Sp, Lt, Sp, w, Sp, Rightarrow, Sp,
                tick, Plus, q, rate, Sp, Le, Sp, next, Close, Sp, Land),
            Seq(Forall, Sp, w, Comma, Sp, onset, Sp, Le, Sp, w, Sp,
                Rightarrow, Sp, next, Eq, tick, Plus, q, rate),
        ]));
    }
}
