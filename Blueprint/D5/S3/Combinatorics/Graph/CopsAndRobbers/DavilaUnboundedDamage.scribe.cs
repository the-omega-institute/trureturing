using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CopsAndRobbers;

internal sealed class DavilaUnboundedDamageDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/davila2026zombiedamage");
    private static readonly LibraryNoteRef Chen =
        LibraryNoteRef.Create("D5/L/GraphMetrics/chen2026zombiedamage");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A family of claw-free graphs has full zombie damage and ordinary damage between one and three.",
        H("Full zombie damage in a claw-free cyclic family"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("davila-unbounded-damage"),
                DeclarationHandle.Create(Owner + "result"),
                H("Full zombie damage with bounded ordinary damage"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For each natural number B there is a finite connected claw-free simple graph of "
                        + "order 5(B + 2). Its zombie damage equals its order and strictly exceeds B times "
                        + "its ordinary damage, which is between one and three. "
                        + "Both games score the departure vertex of a robber move or pass after a "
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
                        "A cop at 0 captures whenever possible and otherwise waits. Every clique vertex "
                        + "is within capture range, so scored departures remain within a single block "
                        + "of at most three vertices outside the clique. "
                        + "For any cop start, the robber can start two cycle steps ahead and pass on the "
                        + "first round, scoring at least one vertex. Thus ordinary damage is between one "
                        + "and three, and m equal to B + 2 gives zombie damage greater than 3B.")),
                    Paragraph(Text(
                        "For every r at least three, an induced star with r leaves contains an induced claw "
                        + "on its center and three leaves. The same witnesses therefore belong to every "
                        + "class in Davila’s definition of c_r. Given any real threshold, choose a natural "
                        + "multiplier above it. Dividing by positive ordinary damage gives a ratio above "
                        + "the multiplier and hence above the threshold. Thus each c_r is +∞."))),
                DescribeRole.Theorem),
            Describe.Remark(
                DescribeId.Create("chen-unboundedness"),
                H("Chen’s unboundedness result"),
                F.Disp(F.Seq(F.Id("c"), F.Underscore, F.Grp(F.Id("r")), F.Eq, F.Plus, F.Infty)),
                AssessedProvenance.FromLiterature(Chen),
                Blocks(Paragraph(Text(
                    "Section 4, Theorem 8 gives a graph of order 2m + 2 for each m at least two. "
                    + "It consists of two disjoint m-cliques and two nonadjacent apexes joined to both cliques. "
                    + "Its ordinary damage is one and its zombie damage is at least m + 1. The survivor "
                    + "responds to multiple shortest-path choices by alternating between apexes and clique "
                    + "vertices. Section 5 deduces that every c_r is infinite for r at least three. "
                    + "The cyclic construction above gives an alternative formal proof of that consequence "
                    + "using the unique midpoint to force zombie moves and the stationary cop to confine "
                    + "scored ordinary departures to one region."))))),
        []));
}
