using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class OddBoundaryCapacityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact full-target timing reduces to feasible directions on a finite probe grid.",
        H("Odd Boundary Capacity for Cooperative Fill Time"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("polycube-boundary-timing-criterion"),
                DeclarationHandle.Create(Prefix + "timing_criterion"),
                H("Exact feasible timing at arbitrary positive widths"),
                StatementSource.FromAuthor(TimingCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "In a wall-free rectangular box of positive block width w, with k bilateral axes and nearest "
                            + "coarse source distance D at least k, some admissible whole-source-block configuration fills the target by "
                            + "tick n precisely when each fine probe has a feasible sign direction with total bilateral "
                            + "saving plus n at least wD. A direction is feasible when its selected bilateral margins plus "
                            + "all unilateral capacities total at least D. Its saving on a bilateral axis is the fine "
                            + "coordinate for a positive sign and w-1 minus that coordinate for a negative sign.")),
                    Paragraph(Text(
                        "To prove necessity, take the outward endpoints on all unilateral coordinates and apply the "
                            + "source distance formula to a source reaching the resulting probe. Its sign choices, arbitrarily "
                            + "extended at zero displacement, supply the inequality and a capacity at least D. For sufficiency, "
                            + "the support-constrained allocation in BoundaryCapacity gives a source of distance exactly D "
                            + "active on every bilateral axis with the desired signs. All in-box sources at that distance "
                            + "provide a single nonempty source family that works for every probe. This criterion also yields "
                            + "the optimum when the universal lower bound cannot be attained."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("polycube-odd-boundary-probe-criterion"),
                DeclarationHandle.Create(Prefix + "probe_criterion"),
                H("Exact finite-probe criterion"),
                StatementSource.FromAuthor(ProbeCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use the wall-free rectangular box, full source blocks and synchronous closed face-neighbor propagation. "
                            + "Let L and R be the margins, k the number of bilateral axes, D the nearest coarse source distance, "
                            + "and w=2h+1. Assume k is at most D. Attainment means some admissible source set first fills "
                            + "the target exactly at the lower threshold wD-kh. For a sign direction, sum the allowed margin on each "
                            + "bilateral axis and the available margin on each other axis. The direction is feasible if that sum is at least D. "
                            + "FineGrid(L,w) is the target grid in the ambient dimension of L, with coordinates from zero through w-1. The direction covers it if the sum of directional savings "
                            + "on bilateral axes is at least kh, using t in the positive direction and 2h-t in the negative direction.")),
                    Paragraph(Text(
                        "For necessity, move the probe to the outward endpoints on one-sided axes. A source reaching that point "
                            + "by the threshold has magnitude sum at least D. Extend its signs on inactive axes to obtain a feasible "
                            + "direction whose savings sum is at least kh. For sufficiency, require a unit of source magnitude on each "
                            + "bilateral axis and use the frozen bounded allocation to distribute the remaining D-k units. For each "
                            + "covered probe the corresponding shell source reaches it by the threshold. Use the complete in-box shell "
                            + "at distance D as a single source set for all probes and apply the lower bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("polycube-odd-boundary-complementary-criterion"),
                DeclarationHandle.Create(Prefix + "complementary_criterion"),
                H("Complementary directions and the resolution at which they are necessary"),
                StatementSource.FromAuthor(ComplementaryCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A complementary pair consists of a feasible direction and its sign reversal. Their sums of bilateral "
                            + "savings add to 2kh at every probe, so one covers each probe. For necessity, suppose every bilateral "
                            + "axis has absolute margin imbalance at most h. Choose the probe at h+L-R along the bilateral axes. "
                            + "A feasible direction covering this probe has capacity no greater than its reversal. Its reversal "
                            + "is therefore feasible too."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("polycube-odd-boundary-family-attainment"),
                DeclarationHandle.Create(Prefix + "family_attainment"),
                H("A family with an exact half-width transition"),
                StatementSource.FromAuthor(FamilyAttainment()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For m at least three, use m+1 bilateral axes with L all one, R=(m,2,...,2), and D=2m+1. "
                            + "The capacities of a direction and its reversal sum to 4m+1, below 2D, so a complementary feasible "
                            + "pair never exists. The resolution condition rules out attaining the bound when h is at least m-1.")),
                    Paragraph(Text(
                        "For smaller h, use the direction that is positive on all m light axes and negative on the first axis, "
                            + "as well as the m directions that are positive on the first axis and exactly one light axis. All are "
                            + "feasible. If a probe is missed by these m+1 directions, let b be the negative centered probe and H the "
                            + "sum of its light coordinates. The strict integer inequalities give H-b0 at least one and "
                            + "b0+2bj-H at least one for every light index j. Sum the latter inequalities and combine the result "
                            + "with H-b0 at least one to obtain b0 at least m-1, impossible when h is smaller."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula TimingCriterion()
    {
        var l = F.Id("L");
        var r = F.Id("R");
        var w = F.Id("w");
        var d = F.Id("D");
        var n = F.Id("n");
        var s = F.Id("s");
        var t = F.Id("t");
        return Disp(new Formula.Aligned([
            Seq(D(0), Sp, Lt, Sp, w, Sp, Land, Sp, Apply("BilateralCount", l, r), Sp, Le, Sp, d,
                Sp, Rightarrow, Sp, Open, Apply("AttainableBy", l, r, w, d, n), Sp, Leftrightarrow, Sp),
            Seq(Forall, Sp, t, Sp, InMacro, Sp, Apply("FineGrid", l, w), Comma, Sp, Exists, Sp, s, Comma, Sp,
                Apply("Feasible", l, r, d, s), Sp, Land, Sp, w, d, Sp, Le, Sp, n, Sp, Plus, Sp,
                Apply("BilateralSaving", l, r, s, t), Close),
        ]));
    }

    private static Formula ProbeCriterion()
    {
        var l = F.Id("L");
        var r = F.Id("R");
        var d = F.Id("D");
        var h = F.Id("h");
        var s = F.Id("s");
        var t = F.Id("t");
        return Disp(new Formula.Aligned([
            Seq(Apply("BilateralCount", l, r), Sp, Le, Sp, d, Sp, Rightarrow, Sp, Open,
                Apply("AttainsOdd", l, r, d, h), Sp, Leftrightarrow, Sp,
                Forall, Sp, t, Sp, InMacro, Sp, Apply("FineGrid", l, Seq(D(2), h, Sp, Plus, Sp, D(1))), Comma, Sp, Exists, Sp, s, Comma, Sp),
            Seq(Apply("Feasible", l, r, d, s), Sp, Land, Sp, Apply("Covers", l, r, h, s, t), Close),
        ]));
    }

    private static Formula ComplementaryCriterion()
    {
        var l = F.Id("L");
        var r = F.Id("R");
        var d = F.Id("D");
        var h = F.Id("h");
        var pair = Apply("Complementary", l, r, d);
        var attains = Apply("AttainsOdd", l, r, d, h);
        return Disp(new Formula.Aligned([
            Seq(Apply("BilateralCount", l, r), Sp, Le, Sp, d, Sp, Rightarrow, Sp,
                Open, Open, pair, Sp, Rightarrow, Sp, attains, Close, Sp, Land),
            Seq(Open, Apply("MarginImbalanceAtMost", l, r, h), Sp, Rightarrow, Sp,
                attains, Sp, Rightarrow, Sp, pair, Close, Close),
        ]));
    }

    private static Formula FamilyAttainment()
    {
        var m = F.Id("m");
        var h = F.Id("h");
        return Disp(Seq(D(3), Sp, Le, Sp, m, Sp, Rightarrow, Sp, Open,
            Open, Apply("FamilyAttains", m, h), Sp, Leftrightarrow, Sp, h, Sp, Lt, Sp, m, Sp, Minus, Sp, D(1), Close,
            Sp, Land, Sp, Neg, Sp, Apply("FamilyComplementary", m), Close));
    }
}
