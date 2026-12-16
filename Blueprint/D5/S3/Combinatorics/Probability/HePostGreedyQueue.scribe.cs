using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;

internal sealed class HePostGreedyQueueDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Probability/HePostGreedyQueue.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/hepost2025shufflesquares");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite input and last-empty renewal in the greedy binary queue.",
        H("Finite input and last-empty renewal in the greedy binary queue"),
        Blocks(
            Node("step", "One input bit", DescribeRole.Definition,
                "Read the input in order, starting from an empty queue. At a nonempty queue, a matching bit deletes " +
                "the head and a mismatching bit is appended at the tail. At the empty queue the bit becomes the only " +
                "entry. This is the greedy update in equation (2.1) of He and Post.",
                AssessedProvenance.FromLiterature(Source)),
            Paragraph(Text(
                "He and Post observe in Section 2.1 that every reachable word has at most two runs. " +
                "From a nonempty queue a match shortens the head run, and a mismatch extends the complementary " +
                "run. Deleting the last head bit leaves the complementary run as the new queue. A step from " +
                "empty creates a single run, so induction covers every finite input.")),
            Node("card_stage_exit", "Counts for a completed stage", DescribeRole.Theorem,
                "Starting at a monochromatic queue of length l+1, an exit to length k uses l matches and k mismatches " +
                "before the forced final match. There are binomial(l+k,k) input words of length l+k+1. An exit to " +
                "length zero returns to the empty queue."),
            Node("card_stage_visit", "Counts for a visit within a stage", DescribeRole.Theorem,
                "Starting at length a+d with a positive, a visit to run lengths a and b in that stage requires d " +
                "matches and b mismatches. There are binomial(d+b,b) input words of length d+b. Stages include their " +
                "entry and exclude their exit, so the visit count also applies for b equal to zero."),
            Node("card_ending_renewal", "Last-empty decomposition", DescribeRole.Theorem,
                "An input ending at a specified queue splits uniquely at the last prefix with empty queue. The " +
                "remaining input has no positive-length return to empty. At fixed input length the count is a " +
                "convolution, because concatenation of the two pieces is a bijection."),
            Node("card_ending_empty", "Exact empty-queue count", DescribeRole.Theorem,
                "A signed nearest-neighbor walk can be encoded from the successive input bits by using the current " +
                "head and the sign of the walk. Its absolute position is the queue length. The encoding is reversible, " +
                "so at time 2t a balanced sign sequence counts an empty queue. This is the empty-return " +
                "count of Proposition 2.2, with the fair weight removed.",
                AssessedProvenance.FromLiterature(Source)),
            Node("card_excursionEnding_le_ballot", "Ballot bound for first-excursion visits", DescribeRole.Theorem,
                "After the initial bit, positive queue lengths encode paths from one that avoid zero. Reflecting the " +
                "steps through the first hit of zero pairs the excluded paths with paths starting at minus one. Either " +
                "initial bit is available."))));

    private static DocumentBlock Node(string name, string title, DescribeRole role, string prose,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name),
            H(title),
            StatementSource.WithoutFormula(),
            provenance ?? AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))),
            role);
}
