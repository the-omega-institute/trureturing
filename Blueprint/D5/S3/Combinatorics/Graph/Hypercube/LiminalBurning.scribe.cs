using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Hypercube;

internal sealed class LiminalBurningDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/bonato2025liminalburning");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With persistent ignition eligibility, the two-liminal burning time of the n-cube is n in dimensions two through six.",
        H("Two-liminal burning on small hypercubes"),
        Blocks(
            Describe.Lean(DescribeId.Create("liminal-winning-horizon"),
                DeclarationHandle.Create(Module + ".Wins"),
                H("Winning within a given horizon"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A vertex is a set of coordinates and neighbors differ in one coordinate. "
                    + "In each round, fire first spreads from previously burned vertices to their neighbors. "
                    + "If the board is unfinished, the Saboteur reveals two unburned, previously unrevealed "
                    + "vertices or all such vertices when fewer than two remain. The Arsonist can ignite any "
                    + "unburned vertex revealed by that point, including one from an earlier round. The winning "
                    + "predicate requires a legal winning reply to every legal reveal."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("liminal-burning-time"),
                DeclarationHandle.Create(Module + ".burningTime"),
                H("Least winning horizon"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take the infimum of winning horizons from the empty burned and revealed sets. "
                    + "The winning set is nonempty in the dimensions of the theorem."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("liminal-burning-time-equality"),
                DeclarationHandle.Create(Module + ".burning_time_eq"),
                H("Exact time with persistent eligibility"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every integer n with 2 ≤ n ≤ 6, the least winning horizon equals n. "
                        + "By the spread phase of round n, the first source reaches every vertex except "
                        + "its antipode. If the antipode is still unburned, it is eligible by the ignition phase, "
                        + "either from a past reveal or because it is the only fresh vertex.")),
                    Paragraph(Text(
                        "For the lower bound, the Saboteur supplies a pair each round. At each branch "
                        + "every older revealed vertex has burned by propagation, so the reply must "
                        + "be one of the two offered vertices. At depth n − 1, each branch has a survivor. "
                        + "Winning horizons are upward closed, so failure at n − 1 excludes all smaller horizons."))),
                DescribeRole.Theorem))));
}
