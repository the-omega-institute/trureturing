using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal;

internal sealed class DavilaDamageRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/davila2026zombiedamage");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A twelve-vertex chordal graph forces at least two damaged vertices with connected domination number three.",
        H("Davila’s chordal damage conjecture"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("davila-chordal-damage-refutation"),
                DeclarationHandle.Create(Owner + "result"),
                H("A counterexample to Davila’s Conjecture 21"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The conjecture asserts that every finite connected chordal graph has equal ordinary "
                        + "and zombie damage numbers and that the common value is at most the floor of half "
                        + "the connected domination number. A vertex scores when the robber completes a "
                        + "move from it after a noncapturing pursuer turn. A pass completes a move. The "
                        + "payoff counts distinct scored vertices over the play, and each damage number "
                        + "is the least uniform bound attainable by a legal pursuer strategy.")),
                    Paragraph(Text(
                        "Begin with a triangle on a, b and c. For each cyclic edge uv, add x, y and z with "
                        + "edges ux, vx, uy, xy, vz and xz. This gives twelve vertices and twenty-one edges. "
                        + "Eliminate all y and z vertices, then all x vertices, then the triangle. "
                        + "The checked order gives chordality by SimpleGraph.IsPEO.isChordal. The triangle "
                        + "is a connected dominating set. The three closed neighborhoods of the y vertices "
                        + "are pairwise disjoint, so every dominating set has at least three vertices.")),
                    Paragraph(Text(
                        "After the cop chooses a start, the robber chooses an x outside the cop’s closed "
                        + "neighborhood. The cop cannot end the first move at x. The only vertex in both "
                        + "closed neighborhoods of y and z is x, so at least one of y and z is outside "
                        + "the cop’s new closed neighborhood. The robber moves there and scores x. After the second "
                        + "noncapturing cop turn the robber passes and scores that second vertex. "
                        + "This strategy works against every legal ordinary cop strategy, so the ordinary "
                        + "damage number is at least two, while the proposed bound is one.")),
                    Paragraph(Text(
                        "The proof settles the universal conjunction in §7, p. 12 of arXiv:2607.16382v1 "
                        + "through its upper bound. The standalone equality question in Problem 25 and "
                        + "exact damage values on the witness are outside the result."))),
                DescribeRole.Theorem,
                   new OpenProblemResolutionClaim(
                       ProblemSlugRef.Create("davila-2026-chordal-damage-bound"),
                       ResolutionKind.Refuted))), []));
}
