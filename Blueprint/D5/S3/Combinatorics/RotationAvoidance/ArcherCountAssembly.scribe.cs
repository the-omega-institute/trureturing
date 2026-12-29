using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherCountAssemblyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inclusion-exclusion combines the two classes of minimum-rooted circular 1432 avoiders.",
        H("Assembling the Circular 1432 Counts"),
        Blocks(
            Node("archer-count-assembly-rooted-word", "Words rooted at the minimum", "RootedWord",
                "For positive n, a rooted word is a permutation of the labels 0 through n minus 1 whose first entry is 0. "
                + "Its successor permutation sends each letter to the next letter, wrapping from the last letter to the first.",
                DescribeRole.Definition),
            Node("archer-count-assembly-three", "Assembling the count for length three",
                "count_eq_formula_three_of_side_counts",
                "Fix positive n. Among rooted words other than the increasing word, consider those whose successor "
                + "permutations avoid a decreasing subsequence of length three. Assume that the number of words split "
                + "at a position into two increasing blocks and the number of words interleaving two increasing "
                + "consecutive value intervals both equal "
                + "(n - 1)^2 / 4. The length-three count then equals 1 + ((n - 2)^2 + 1) / 2. "
                + "For n at least three, the two classes share n - 2 words, and the increasing word contributes one more.",
                DescribeRole.Theorem),
            Node("archer-count-assembly-four", "Assembling the count for length four",
                "count_eq_formula_four_of_side_counts",
                "Fix positive n. When n is at least three, exclude the increasing word from each rooted class. "
                + "Assume that each class then has 2^(n - 2) - n^2 / 4 words whose successor permutations contain "
                + "a decreasing subsequence of length four. Removing their union from the unrestricted count "
                + "gives 2^(n - 1) - (3 * (n - 2) + 1) / 2. For n at most two the count is one.",
                DescribeRole.Theorem),
            Node("archer-count-assembly-positive-target", "Reduction to the four side cardinalities",
                "wishpool_target_of_side_counts",
                "Assume both side cardinalities in the length-three result for every positive n and both side "
                + "cardinalities in the length-four result for every n at least three. Then the circular 1432 count "
                + "equals the closed form for every positive n and k. The length-three result counts survivors, "
                + "the length-four result subtracts failures, and the cases k = 1, k = 2 and k at least five "
                + "follow from the exact counts for those ranges.",
                DescribeRole.Theorem),
            Paragraph(Text("Subtraction is truncated at zero and division is rounded down."))), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
