using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Hypercube;

internal sealed class LiminalBurningDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/bonato2025liminalburning");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The persistent reveal game has a capacity parameter. At capacity two its least winning horizon is the dimension on cubes of dimensions two through six.",
        H("Persistent liminal burning and the two-liminal strategy"),
        Blocks(
            Describe.Lean(DescribeId.Create("wins"),
                DeclarationHandle.Create(Module + ".Wins"),
                H("Winning within a given horizon"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                        "A vertex is a set of coordinates. Neighbors differ in one coordinate. Each round first "
                        + "propagates fire across one edge from every previously burned vertex. If the cube remains "
                        + "unfinished, a legal menu consists of k fresh vertices, or the entire fresh set when it "
                        + "has fewer than k vertices.")),
                    Paragraph(Text(
                        "A fresh vertex is unburned after propagation and has never been revealed. The Arsonist "
                        + "may ignite any unburned vertex revealed by that point, including an earlier reveal. "
                        + "Bounded victory requires an eligible winning reply to every legal menu. A completed "
                        + "spread ends the round."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("burningtime"),
                DeclarationHandle.Create(Module + ".burningTime"),
                H("Least winning horizon"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                        "Take the infimum of the winning horizons from the empty burned and revealed sets. The "
                        + "winning set is nonempty in the ranges of the exact theorems."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("tablestrategy"),
                DeclarationHandle.Create(Module + ".tableStrategy"),
                H("Explicit pair strategies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                        "The strategy tree chooses a pair in each internal node and has one branch for each "
                        + "reply. A leaf specifies a surviving vertex. The checker uses the distance from previous "
                        + "sources to test freshness, the burning of older reveals and the survivor at the "
                        + "deadline."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("burning-time-eq"),
                DeclarationHandle.Create(Module + ".burning_time_eq"),
                H("Exact two-liminal time"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                        "At capacity two, the least winning horizon is n whenever 2 ≤ n ≤ 6. After the spread in "
                        + "round n only the first source's antipode can remain unburned. That antipode is either "
                        + "already revealed or must be offered as the sole fresh vertex.")),
                    Paragraph(Text(
                        "The lower bound uses the checked pair strategies through round n − 1. At every branch, "
                        + "older reveals have burned after propagation so either reply from the pair leads to the "
                        + "checked child. Winning horizons are upward closed."))),
                DescribeRole.Theorem))));
}
