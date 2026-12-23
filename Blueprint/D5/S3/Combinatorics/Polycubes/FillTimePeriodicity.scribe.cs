using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FillTimePeriodicityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bounded correction to the convex full-block timing rate is eventually periodic.",
        H("Eventual Periodicity of Optimal Cooperative Fill Time"),
        Blocks(Describe.Lean(
            DescribeId.Create("polycube-eventual-fill-time-period"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Polycubes/FillTimePeriodicity.eventual_optimal_fill_period"),
            H("Exact recurrence for all sufficiently large widths"),
            StatementSource.FromAuthor(Recurrence()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix the coarse rectangular margins and a reachable nearest distance D in the wall-free whole-block model. "
                    + "When D is at least k, every feasible direction has a witnessing offset at distance D "
                    + "with nonzero displacement of the prescribed sign on each of the k bilateral axes. "
                    + "Reachability gives a nonempty family of feasible signs and a minimum-norm point v of their convex hull Q. "
                    + "The rate is rho=D-k/2+NormOne(v)/2. At each positive integer width w, N(w) is the least tick "
                    + "attained by an admissible source configuration.")),
                Paragraph(Text(
                    "Take a rational optimizer of the continuous sign problem on the unit cube. An extreme point of the "
                    + "maximizing face has active constraint rows of full column rank. A nonzero vector in their kernel "
                    + "would give opposite feasible perturbations, contradicting extremeness. The integer Gram matrix "
                    + "of the active rows is positive definite, and its adjugate clears denominators.")),
                Paragraph(Text(
                    "Doubling a common denominator gives a positive even width increment q. The associated integer "
                    + "translation preserves coordinate parity in the doubled centered probe grid. It guarantees a one-sided "
                    + "increment of the finite support value. In each residue class modulo q, the nonnegative scaled "
                    + "correction is integer and nonincreasing, so it is constant from its first minimum onward. "
                    + "The exact timing criterion converts this into a least-tick advance by at least q times rho "
                    + "at every positive width, with equality once the correction stabilizes. The uniform error bound "
                    + "identifies the increment. No numerical upper bound for the onset or least period "
                    + "is asserted."))),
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
                Exists, Sp, v, Sp, InMacro, Sp, hull, Comma, Sp, Apply("MinimizesNormOne", v, hull), Sp, Land),
            Seq(Exists, Sp, n, Comma, Sp, Apply("LeastFeasibleTicks", l, r, d, n), Sp, Land,
                Exists, Sp, q, Comma, Sp, D(0), Sp, Lt, Sp, q, Sp, Land, Sp, Apply("Even", q), Sp, Land),
            Seq(Open, Forall, Sp, w, Comma, Sp, D(0), Sp, Lt, Sp, w, Sp, Rightarrow, Sp,
                tick, Plus, q, rate, Sp, Le, Sp, next, Close, Sp, Land),
            Seq(Exists, Sp, onset, Comma, Sp, Forall, Sp, w, Comma, Sp, onset, Sp, Le, Sp, w, Sp,
                Rightarrow, Sp, next, Eq, tick, Plus, q, rate),
        ]));
    }
}
