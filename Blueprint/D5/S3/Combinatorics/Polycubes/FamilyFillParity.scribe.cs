using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FamilyFillParityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/FamilyFillParity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The asymmetric margin family has an exact optimum at every positive width.",
        H("Exact Parity Correction for the Asymmetric Fill Family"),
        Blocks(Describe.Lean(
            DescribeId.Create("polycube-family-exact-parity-tick"),
            DeclarationHandle.Create(Prefix + "family_exact_tick"),
            H("The least full-target tick for each width"),
            StatementSource.FromAuthor(ExactTick()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let m be at least three. Take m+1 bilateral axes with all left margins one, right margins "
                        + "m on the first axis and two on every other axis, and nearest coarse distance 2m+1. "
                        + "The model is a wall-free rectangle with synchronous closed face-neighbor propagation "
                        + "from whole source blocks. Define r=w-1 for a positive integer block width w. The least "
                        + "feasible full tick is w(2m+1)-((m+1)r-p)/2, where p is specified by the following cases.")),
                Paragraph(Text(
                    "For r=2h, p=2 floor(h/(m-1)). For odd r below m-2, p=r+2-m. For odd r at least m-2 and "
                        + "even m, p is the largest positive odd integer at most r/(m-1). For odd r at least m-2 "
                        + "and odd m, p=2 floor((r-(m-2))/(2(m-1))). The numerator (m+1)r-p is nonnegative and even.")),
                Paragraph(Text(
                    "A feasible direction is negative on the first axis and positive on all remaining axes, or "
                        + "positive on the first axis and on a nonempty subset of the remaining axes. On the grid "
                        + "with coordinates of the same parity as r, choose the sign giving the smallest dot product "
                        + "with the negative doubled centered probe. The all-positive tail and the single-positive tail "
                        + "directions bound this minimum. At small odd r, a direction positive exactly on negative tail "
                        + "coordinates handles mixed-sign probes. An explicit probe with equal tail coordinates attains "
                        + "the maximal minimum for each parity case. Substitute into the exact finite timing criterion."))),
            DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula ExactTick()
    {
        var m = F.Id("m");
        var w = F.Id("w");
        var n = F.Id("n");
        var tick = Apply("FamilyTick", m, w);
        return Disp(new Formula.Aligned([
            Seq(D(3), Sp, Le, Sp, m, Sp, Land, Sp, D(0), Sp, Lt, Sp, w, Sp, Rightarrow, Sp,
                Open, Apply("FamilyFeasibleBy", m, w, tick), Sp, Land),
            Seq(Open, Forall, Sp, n, Comma, Sp, Apply("FamilyFeasibleBy", m, w, n), Sp, Rightarrow, Sp,
                tick, Sp, Le, Sp, n, Close, Close),
        ]));
    }
}
