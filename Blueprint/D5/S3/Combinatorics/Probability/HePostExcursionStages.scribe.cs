using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;

internal sealed class HePostExcursionStagesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Probability/HePostExcursionStages.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/hepost2025shufflesquares");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The He–Post limit for every two-run word.",
        H("The He–Post limit for every two-run word"),
        Blocks(
            Node("tsum_excursion_twoRuns", "The excursion visit sum by stages", DescribeRole.Theorem,
                "Every finite first-excursion input ending at the specified word decomposes into the initial bit, a " +
                "sequence of completed stages with positive exit lengths, and an input staying in the final stage. The " +
                "decomposition is a bijection. Summing the fair weights by total input length gives the excursion " +
                "visit sum, and summing by stage index gives the series of stage contributions."),
            Node("tendsto_twoRuns", "Exact fixed-word limit", DescribeRole.Theorem,
                "For either head bit i, let w consist of a copies of i followed by b copies of its complement, with a " +
                "positive and b arbitrary. The ratio of the probability of w at time 2t+a+b to the empty-queue " +
                "probability at time 2t tends to the sum over h from zero of h to the power a−1 times (h+1) to the " +
                "power b divided by (h+1) to the power a times (h+2) to the power b+1. All exponents are natural, so " +
                "the h=0 term uses 0⁰=1 when a=1. The case b=0 gives the monochromatic word. " +
                "The stage decomposition and last-empty renewal give this series for the general limit requested " +
                "in Section 5 of He and Post.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("he-post-2025-greedy-queue-two-run-limit"), ResolutionKind.Proved)))));

    private static DocumentBlock Node(string name, string title, DescribeRole role, string prose,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))),
            role,
            openProblemResolutionClaim: resolution);
}
