using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polyomino;

internal sealed class MarikovPeriodicSnakeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/marikov2026polyominoinclusion");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two copies of a nonempty four-direction move word on the square lattice certify its infinite repetition.",
        H("The two-copy test for periodic snakes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("marikov-periodic-snake-implication"),
                DeclarationHandle.Create(Module + ".marikov_8_4"),
                H("Marikov’s §8(4) implication"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Start at the origin and follow the unit east, north, west and south moves "
                        + "of a nonempty finite word Q. A snake trace has distinct vertices, side "
                        + "adjacency at consecutive steps and no side contact at nonconsecutive "
                        + "indices. Side adjacency is Manhattan distance one. Corner contacts "
                        + "are permitted. If QQ is a snake word, the infinite repetition of Q "
                        + "is a snake word.")),
                    Paragraph(Text(
                        "Put n = |Q| and let d be the displacement after n moves. The fundamental "
                        + "block contains vertices with indices 0 through n−1. Its endpoint at "
                        + "index n belongs to the next block. The two-copy trace includes the "
                        + "vertex at index 2n. Distinctness gives nonzero displacement and "
                        + "disjointness of the fundamental block from its immediate translate.")),
                    Paragraph(Text(
                        "The full lattice separation proof uses the least intersecting shift "
                        + "and a strip-crossing argument. On the rectangle of pairwise vertex "
                        + "differences, the increments of the discrete angle cancel on elementary "
                        + "squares. The boundary increments force an intersection with the "
                        + "intermediate translate. This gives disjointness at every positive shift.")),
                    Paragraph(Text(
                        "A distant side contact would extend a walk in the fundamental block "
                        + "by one edge. The resulting walk has endpoints separated by a positive "
                        + "multiple of d, so it contains a pair at displacement d. This either "
                        + "violates immediate disjointness or, when one witness is the new "
                        + "endpoint, violates disjointness at a neighboring positive shift."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("marikov-periodic-snake-equivalence"),
                DeclarationHandle.Create(Module + ".marikov_8_4_iff"),
                H("Exact two-copy criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The infinite repetition is a snake if and only if its first two periods "
                    + "form a snake. The reverse implication restricts the infinite trace to "
                    + "indices 0 through 2n. The theorem quantifies over every nonempty period. "
                    + "A one-letter period gives a ray. The empty word gives a singleton finite "
                    + "trace and defines no infinite repetition."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("marikov-2026-periodic-snake-two-copies"),
                    ResolutionKind.Proved)))));
}
