using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class RemainderFillCostDocument : IScribeDocumentDefinition
{
    private const string Gid =
        "D5/S3/Combinatorics/Polycubes/RemainderFillCost.fastCosts_spec";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two block scans along each capacity residue compute the exact fixed-probe cost table.",
        H("Sliding Minima for Fixed-Probe Fill Costs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-probe-cost-table"),
                DeclarationHandle.Create(Gid),
                H("Exact table values and position visits"),
                StatementSource.FromAuthor(Result()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix n gap classes and a natural maximum demand T. Each class has natural weight g, " +
                        "size m and low count l at most m, with nonnegative lower coordinate a. " +
                        "For every demand from zero to T the resulting optional integer equals the " +
                        "original remaining-capacity recurrence. Each demand in range has a slot. An empty option in that slot denotes an unreachable demand. " +
                        "An admissible multi-gap profile supplies these hypotheses.")),
                    Paragraph(Text(
                        "The class cost is affine on counts from zero through l and from l plus one through m. " +
                        "On a range with lower and upper counts L and U, write the cost as s times p plus b. " +
                        "With positive weight g and demand g times k plus residue d, set q to k minus p " +
                        "for the counts at most k. The resulting score is s times k plus b plus the " +
                        "tail value at g times q plus d, minus s times q. This is a clipped trailing window " +
                        "with q bounded above by k minus L and below by the nonnegative part of k minus U.")),
                    Paragraph(Text(
                        "Once a count covers the whole demand, the tail value is the value at zero. " +
                        "The least legal saturating count suffices because both slopes are nonnegative. " +
                        "If there is no such count or the zero tail is unreachable, that term is absent. " +
                        "A zero weight leaves the demand unchanged and has its minimum at count zero.")),
                    Paragraph(Text(
                        "Partition each residue row into blocks of the relevant window length. A forward " +
                        "scan accumulates block-prefix minima and a backward scan accumulates suffix minima. " +
                        "Each clipped window combines at most one saved prefix and one saved suffix. " +
                        "The rows partition all T plus one demands. Per row position each affine interval " +
                        "uses at most four visits, including the two scans, window combination and tail-zero " +
                        "comparison. One further pass combines the interval values. Initialization of the " +
                        "empty-tail table adds T plus one visits.")),
                    Paragraph(Text(
                        "The visit count is an evaluation model for these passes. Each visit uses a bounded " +
                        "number of scalar comparisons, integer operations and array accesses. The count excludes residue directory entries. Maximization " +
                        "over probes, bit complexity, and actual wall-clock performance are outside the bound. " +
                        "Lemire, arXiv cs/0610046, Section 2 describes the related ordinary-window scans of " +
                        "van Herk and Gil–Werman. The class recurrence also needs residue indexing, clipping, " +
                        "partial rows and saturation."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Result()
    {
        var t = F.Id("t");
        var T = F.Id("T");
        var n = F.Id("n");
        return Disp(new Formula.Aligned([
            Seq(Open, Forall, Sp, t, Sp, Le, Sp, T, Comma, Sp, Apply("Lookup", t),
                Sp, Eq, Sp, Apply("Some", Apply("MinCost", t)), Close, Sp, Land),
            Seq(Apply("Visits", n, T), Sp, Le, Sp, Open, Num(9), n, Plus, Num(1),
                Close, Open, T, Plus, Num(1), Close)
        ]));
    }
}
