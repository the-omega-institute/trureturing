using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeshPattern;

internal sealed class SeparableHistogramDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeshPattern/SeparableHistogram.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/gaokitaevlili2026separablemesh");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed histograms for separable permutations.",
        H("Signed histograms for separable permutations"),
        Blocks(
            Node("gao-1-separablehistogram", "Count transport across marking splits", "stateCounts_eq_convolution",
                "A bijective split of a marking into an admissible pair of child markings transports the marking counts to the convolution of the two child vectors. Each pair of states contributes the product of their counts when its transition lands at the specified state."),
            Node("gao-2-separablehistogram", "Counting the least signed cut", "signedHistogram_eq_card",
                "For every length, sign and profile, the signed recurrence counts the fiber of separable permutations with that sign at their least cut and that profile. The left child is a singleton or has opposite sign, and the right child is any positive-size separable permutation."),
            Node("gao-3-separablehistogram", "Literal coefficients from state transitions", "coefficient_eq_literal_of_transitions",
                "For any finite marking-state space satisfying the degree, split transport, increasing-pair and occupied-cell laws, the recurrence returns the literal occurrence coefficient for every mask, size and count. The input for size one is the marking vector of the singleton.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
