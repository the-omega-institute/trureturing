using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherBinaryRunCountsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/archer2024pattern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Run parameters count the binary words that occur in the positional and value cutoff criteria.",
        H("Counting Binary Run Forms"),
        Blocks(
            Node("pairs", "Alternating pairs", "alternatingPairs",
                "The list consists of q copies of the pair 10 and is empty for q equal to zero.",
                DescribeRole.Definition),
            Node("exception-word", "Length-four exception word", "exceptionWord",
                "The word consists of a plus one zeros, q copies of 10, and d plus one ones.",
                DescribeRole.Definition),
            Node("position-three-word", "Positional length-three word", "positionThreeWord",
                "The word consists of a plus one zeros, q plus one copies of 10, and b further zeros.",
                DescribeRole.Definition),
            Node("exception-membership", "Length-four exception grammar", "IsLengthFourException",
                "A list belongs to the grammar if it is a length-four exception word for some natural parameters a, q, and d.",
                DescribeRole.Definition),
            Node("position-three-membership", "Positional length-three grammar", "IsPositionLengthThree",
                "A list belongs to the grammar if it is a positional length-three word for some natural parameters a, q, and b.",
                DescribeRole.Definition),
            Node("value-three-membership", "Value length-three grammar", "IsValueLengthThree",
                "A list belongs to the grammar if it is a length-four exception word followed by a single zero.",
                DescribeRole.Definition),
            Node("fixed-endpoints", "Words with endpoints zero and one", "End01",
                "A length-n bit function belongs to this type when its list in index order has first bit zero "
                + "and last bit one.", DescribeRole.Definition),
            Node("endpoints-iff", "Reading the fixed endpoints", "endpoints_iff",
                "For positive length, the list endpoint conditions are equivalent to evaluation yielding zero "
                + "at index zero and one at index n minus one.", DescribeRole.Theorem),
            Node("runs-four", "Run indices for length-four exceptions", "RunsFour",
                "The pair (q, a) records the number of one runs minus one and the initial zero count minus one. "
                + "Here q is less than n divided by two and a is less than one plus the difference between n "
                + "and twice (q plus one). The bounds use natural-number arithmetic.", DescribeRole.Definition),
            Node("runs-two", "Run indices for length-three words", "RunsTwo",
                "The pair (q, a) uses the same run indices. Here q is less than (n minus one) divided by two "
                + "and a is less than the difference between n and twice (q plus one). "
                + "The bounds use natural-number arithmetic.", DescribeRole.Definition),
            Node("exception-equiv", "Run parameters for length-four exceptions", "lengthFourExceptionEquiv",
                "The length-n exception words with fixed endpoints correspond bijectively to RunsFour. "
                + "Reading the initial zeros and the one runs recovers the two indices. The total length then fixes "
                + "the size of the final one block.", DescribeRole.Definition),
            Node("position-three-equiv", "Run parameters for positional length-three words", "positionThreeEquiv",
                "The length-n positional words correspond bijectively to RunsTwo. The same two "
                + "indices recover the initial block and the alternating pairs, and the total length fixes the "
                + "number of trailing zeros, which may be zero.", DescribeRole.Definition),
            Node("value-three-equiv", "Run parameters for value length-three words", "valueThreeEquiv",
                "The length-n value words correspond bijectively to RunsTwo. For positive n, "
                + "remove the last zero, read the run indices of the remaining exception word, and restore the "
                + "last zero to invert the procedure. Both types are empty at n equal to zero.", DescribeRole.Definition),
            Node("exception-card", "Count of length-four exceptions", "card_length_four_exceptions",
                "For every n, the fixed-endpoint exception class has cardinality n squared divided by four, "
                + "with the quotient rounded down.", DescribeRole.Theorem),
            Node("candidate-card", "Count outside the length-four exception grammar", "card_length_four_candidates",
                "For n at least two, the fixed endpoints leave n minus two free bits. Subtracting the exception count "
                + "from two to that power gives the number of remaining words.", DescribeRole.Theorem),
            Node("candidate-card-all", "Count outside the grammar for all lengths", "card_length_four_candidates_all",
                "For n below two there are no words with the required endpoints. For all other n, the count is "
                + "two raised to the power (n minus two), less the floor of n squared divided by four.", DescribeRole.Theorem),
            Node("position-three-card", "Count of positional length-three words", "card_position_length_three",
                "For every n, the count is the square of the natural-number difference n minus one, divided by "
                + "four and rounded down.", DescribeRole.Theorem),
            Node("value-three-card", "Count of value length-three words", "card_value_length_three",
                "The same run parameters give the same count on the value side for every n, namely the square "
                + "of the natural-number difference n minus one, divided by four and rounded down.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("archer-binary-runs-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
