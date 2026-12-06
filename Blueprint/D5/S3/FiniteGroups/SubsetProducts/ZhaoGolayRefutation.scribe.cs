using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.SubsetProducts;

internal sealed class ZhaoGolayRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/zhao2025zeros");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rank-twelve shortened Golay quotient violates the first implication of Zhao's Conjecture 6.2.",
        H("Nineteen terms in a shortened Golay quotient"),
        Blocks(
            Entry("zhao-forces", "Forces", "Bounded zero-sum forcing", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "For every sequence Fin n → G, a nonempty set of at most u positions has sum zero. "
                + "Selecting positions allows repeated values in the sequence."),
            Entry("zhao-davenport", "IsDavenport", "The Davenport constant", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "D is the least n for which Forces G n n holds. A sequence of length n has at most n "
                + "positions, and a forcing length applies to every longer sequence by restriction."),
            Entry("zhao-invariant-factors", "InvariantFactors", "Invariant factors", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "The r cyclic factors have sizes at least two in divisibility order. The group is "
                + "additively isomorphic to their product, so r is its invariant-factor rank."),
            Entry("zhao-upper-claim", "claim", "Conjecture 6.2, first implication", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "For every finite abelian group G, rank r, invariant-factor tuple, and naturals D and k, "
                + "assume the tuple gives an invariant-factor decomposition of G, r ≥ 2, D is the "
                + "Davenport constant and equals one plus the sum of the factor sizes minus one, "
                + "k > 0, and exp(G) ≤ D − k ≤ D. If D + 1 ≤ 2(D − k), some length n ≤ D + k "
                + "forces a nonempty zero sum of at most D − k terms. The inequality uses twice the "
                + "length bound so it preserves the paper's half-integer threshold."),
            Entry("zhao-shortened-code", "shortenedCode", "The seven-dimensional subcode", DescribeRole.Definition,
                AssessedProvenance.FromRepo(Source),
                "Restrict extended Golay words to the first five coordinates. The kernel has dimension "
                + "at least seven. Choose a seven-dimensional subspace and delete those five zero "
                + "coordinates. Deletion is injective on the kernel and preserves weight, so every "
                + "nonzero word of shortenedCode has weight at least eight."),
            Entry("zhao-quotient", "G", "The rank-twelve quotient", DescribeRole.Definition,
                AssessedProvenance.FromRepo(Source),
                "G is the space of nineteen-coordinate binary words modulo shortenedCode. "
                + "Its dimension is 19 − 7 = 12, so it has twelve invariant factors of size two."),
            Entry("zhao-sequence", "golaySequence", "The nineteen coordinate classes", DescribeRole.Definition,
                AssessedProvenance.FromRepo(Source),
                "Each term is the quotient class of a coordinate vector. A nonempty set of positions "
                + "sums to zero exactly when its indicator word belongs to shortenedCode. The weight "
                + "of the indicator is the number of positions, which must be at least eight."),
            Entry("zhao-rank-twelve-refutation", "result", "The bound fails at equality", DescribeRole.Theorem,
                AssessedProvenance.FromRepo(Source),
                "Every thirteen vectors in G are linearly dependent. Over the binary field the support "
                + "of a nontrivial dependence gives a nonempty zero sum. A twelve-vector basis has no "
                + "nonempty zero sum, giving D(G) = 13. The invariant factors give D*(G) = 13, and "
                + "G is nonzero and killed by two, so exp(G) = 2. At k = 6, D − k = 7 = (D + 1)/2. "
                + "A forcing length at most 19 would force a short zero sum in the nineteen coordinate "
                + "classes by restriction, contrary to their weight bound. Zhao's remark after "
                + "Theorem 1.11 gives a separate rank-four counterexample."))));

    private static DocumentBlock.Describe Entry(string id, string name, string title,
        DescribeRole role, AssessedProvenance provenance, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(prose))), role);
}
