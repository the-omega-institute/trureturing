using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutations;

internal sealed class DesaiFiniteOverlapDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The overlap law, split-pair involution, and finite estimates for uniform subsets.",
        H("Finite overlap estimates for two uniform subsets"),
        Blocks(
            Theorem("sampleMean_overlap", "The overlap law",
                "For a fixed first support and a uniformly sampled second support, partition the sample by its intersection size. Choosing the intersection and the remaining elements gives the two binomial factors in the probability mass."),
            Theorem("overlap_binomial_moment", "Binomial moments of the overlap",
                "Count each subset of the intersection of the given size once by summing over the possible prescribed members of the second support. The first and second moments follow by taking the prescribed sizes one and two."),
            Theorem("abs_parityKernel_le_residualMass", "Parity cancels on samples that split a pair",
                "The first split pair has one selected endpoint. Exchanging the endpoints preserves the first split index and reverses overlap parity, so the signed sum reduces to samples with no split."),
            Theorem("split_count_second_moment", "The second moment of the split count",
                "Count one split and two distinct splits by specifying the selected and excluded endpoints. Summing over pairs gives the second moment used in the parity bound."),
            Theorem("miss_exponential_moment", "An exponential moment of misses",
                "If n is at most twice k, the probability of missing any prescribed set is at most one half raised to its cardinality. Expanding the exponential moment by subsets of missed positions gives the bound (3/2) to the power k."))));

    private static DocumentBlock Theorem(string name, string title, string text) =>
        Describe.Lean(DescribeId.Create("desai-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), DescribeRole.Theorem);
}
