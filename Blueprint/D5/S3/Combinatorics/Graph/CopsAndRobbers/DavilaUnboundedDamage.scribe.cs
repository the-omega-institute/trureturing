using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CopsAndRobbers;

internal sealed class DavilaUnboundedDamageDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/davila2026zombiedamage");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The zombie-to-ordinary damage ratios are unbounded on finite connected claw-free graphs.",
        H("Davila’s Problem 23"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("davila-unbounded-damage"),
                DeclarationHandle.Create(Owner + "result"),
                H("Unbounded damage ratios on claw-free graphs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For each natural number B there is a finite connected claw-free simple graph with "
                        + "positive ordinary damage and zombie damage strictly greater than B times ordinary "
                        + "damage. Both games score the departure vertex of a robber move or pass after a "
                        + "noncapturing pursuer turn. Each vertex scores at most once.")),
                    Paragraph(Text(
                        "For every m at least two, start with the cycle of order 5m and make the vertices "
                        + "with residues 0 and 4 modulo five a clique. The cycle gives connectivity. "
                        + "Every vertex outside the clique has two neighbors, and every clique vertex "
                        + "has at most one neighbor outside the clique. These properties rule out an induced claw.")),
                    Paragraph(Text(
                        "At every vertex i, the vertex two steps ahead is distinct and nonadjacent, with "
                        + "i + 1 as the unique common neighbor. The survivor starts two steps ahead of the "
                        + "zombie and advances one edge each round. The zombie must take the midpoint, "
                        + "and the survivor restores the gap. This play scores all 5m vertices.")),
                    Paragraph(Text(
                        "A cop at 0 can capture throughout the clique and otherwise wait. Scored departures "
                        + "remain within a single block of at most three vertices outside the clique. "
                        + "For any cop start, the robber can start two cycle steps ahead and pass on the "
                        + "first round, scoring at least one vertex. Thus ordinary damage is between one "
                        + "and three, and m equal to B + 2 gives zombie damage greater than 3B.")),
                    Paragraph(Text(
                        "For every r at least three, an induced star with r leaves contains an induced claw "
                        + "on its center and three leaves. The same witnesses therefore belong to every "
                        + "class in Davila’s definition of c_r. Given any real threshold, choose a natural "
                        + "multiplier above it. Dividing by positive ordinary damage gives a ratio above "
                        + "the multiplier and hence above the threshold. Thus each c_r is +∞."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("davila-2026-unbounded-damage-ratios"),
                    ResolutionKind.Proved))), []));
}
