using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;

internal sealed class HePostRenewalLimitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Probability/HePostRenewalLimit.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/hepost2025shufflesquares");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed-word renewal limit.",
        H("The fixed-word renewal limit"),
        Blocks(
            Paragraph(Text(
                "At times 2t the empty-queue probability is positive by the central binomial count. Dividing this " +
                "probability by itself gives c(ε)=1 in the normalization of He and Post.")),
            Node("summable_r", "First-excursion visit probabilities are summable", DescribeRole.Theorem,
                "For a fixed nonempty queue, the ballot bound and the central binomial bounds give an upper bound " +
                "by a constant times (j+1) to the power minus three halves for the first-excursion visit " +
                "probabilities."),
            Node("tendsto_normalized_queue", "Convergence at a fixed nonempty word", DescribeRole.Theorem,
                "For a fixed nonempty word of length k, divide its probability at time 2t+k by the empty-queue " +
                "probability at time 2t, as in Section 5 of He and Post, arXiv 2512.12077v1. The renewal sum over j at " +
                "most t/2 converges by summable domination and the fixed-j ratio limit. The remaining sum tends to " +
                "zero by the ballot bound and the reciprocal square-root bound for the central binomial probabilities."))));

    private static DocumentBlock Node(string name, string title, DescribeRole role, string prose) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))),
            role);
}
