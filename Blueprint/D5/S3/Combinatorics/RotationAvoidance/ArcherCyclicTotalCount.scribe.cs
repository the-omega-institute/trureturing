using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherCyclicTotalCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherCyclicTotalCount.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/archer2024pattern");
    private static readonly LibraryNoteRef Rotations = LibraryNoteRef.Create("D5/L/PermutationPatterns/egecioglu2026rotations");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rooting a cycle at its minimum counts the cycles that avoid 1432 in every rotation before imposing a one-line cutoff.",
        H("Total count of circular 1432 avoiders"),
        Blocks(
            Node("archer-cyclic-total-count-rooted-equivalence", "Bijection with circular words rooted at one", "singleCycleAvoidersEquivCircularAvoiders",
                "For positive n, read a single cycle on the zero-based labels from zero and add one to every label. This bijects the cycles avoiding 1432 in every cycle form with permutations of one through n that start at one and avoid 1432 in every rotation. The inverse recovers the cyclic successor of each label.", DescribeRole.Definition),
            Node("archer-cyclic-total-count-cardinality", "Enumeration of circular 1432 avoiders", "card_singleCycle_avoids1432",
                "For every positive n there are 2^n + 1 - (2n + C(n, 3)) single cycles avoiding 1432 in every cycle form, with natural-number subtraction. Rotating the forbidden pattern gives 4321, and complementing gives the circular 1234 count. Removing the minimum from a 1234-avoiding circle rooted there and relabeling the tail reduces the count to permutations of size n - 1 avoiding 123 and 3412.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source, Rotations),
            Blocks(Paragraph(Text(prose))), role);
}
