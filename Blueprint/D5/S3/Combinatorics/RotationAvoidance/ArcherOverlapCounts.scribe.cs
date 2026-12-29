using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherOverlapCountsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/archer2024pattern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting swaps of adjacent intervals gives the overlap corrections for the two decreasing-pattern cutoffs.",
        H("Counts for the rooted overlap"),
        Blocks(
            Node("archer-overlap-counts-rooted-overlap", "Rooted nonidentity overlap", "RootedNonidentityOverlap",
                "For positive n, take the nonidentity permutation words beginning at zero that split into two increasing position blocks and also interleave two increasing consecutive value intervals.", DescribeRole.Definition),
            Node("archer-overlap-counts-rooted-equivalence", "Bijection from cut triples to overlap words", "rootedOverlapEquiv",
                "For positive n, each strictly increasing triple of labels from zero through n - 1 gives an overlap word by adding one to all three entries and using them as swap cuts. The word determines the cuts uniquely, and beginning at zero guarantees that all three cuts are positive.", DescribeRole.Definition),
            Node("archer-overlap-counts-survives-three", "Cut test for avoiding a decreasing triple", "survivesThree_iff",
                "For positive n, the one-line successor of the word corresponding to a cut triple avoids a decreasing subsequence of length three exactly when the last cut is n and the lower swapped interval has length one.", DescribeRole.Theorem),
            Node("archer-overlap-counts-contains-four", "Cut test for containing a decreasing quadruple", "containsFour_iff",
                "For positive n, the one-line successor of the word corresponding to a cut triple contains a decreasing subsequence of length four exactly when the last cut is below n and at least one swapped interval has length greater than one.", DescribeRole.Theorem),
            Node("archer-overlap-counts-card-survives-three", "Overlap size at the triple cutoff", "card_overlap_survivesThree",
                "For positive n, the number of rooted nonidentity overlap words whose one-line successor avoids a decreasing triple is n - 2 in the natural numbers. Choosing the first cut fixes the other two.", DescribeRole.Theorem),
            Node("archer-overlap-counts-card-contains-four", "Overlap size among words containing a quadruple", "card_overlap_containsFour",
                "For positive n, the number of rooted nonidentity overlap words whose one-line successor contains a decreasing quadruple is C(n - 1, 3) - (n - 3). Among triples below n, exclude the consecutive triples, which have both swapped intervals of length one. Subtraction is in the natural numbers.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
