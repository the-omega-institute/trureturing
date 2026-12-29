using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherCountingArithmeticDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite run sums and overlap corrections yield the closed forms for the two decreasing-pattern cutoffs. Division and subtraction are in the natural numbers. C(m, j) denotes a binomial coefficient.",
        H("Arithmetic of the cutoff counts"),
        Blocks(
            Node("archer-counting-arithmetic-half-square", "Doubling the quarter-square quotient", "two_mul_square_div_four",
                "For every natural m, 2 * (m^2 / 4) = m^2 / 2. A square leaves remainder zero or one on division by four, so that remainder contributes nothing to the half quotient.", DescribeRole.Theorem),
            Node("archer-counting-arithmetic-sum-at-most-two", "Run sum at decreasing length at most two", "sum_runs_length_at_most_two",
                "For every natural n, sum n - 2r over the integers r from one through (n - 1) / 2. The sum is (n - 1)^2 / 4 and counts the nonidentity choices on each side at the triple cutoff.", DescribeRole.Theorem),
            Node("archer-counting-arithmetic-sum-four-exceptions", "Run sum for exceptions to quadruple containment", "sum_runs_length_four_exceptions",
                "For every natural n, summing (n - 2r) + 1 over the integers r from one through n / 2 gives n^2 / 4. This is the exception term removed from each side when counting words whose successors contain a decreasing quadruple.", DescribeRole.Theorem),
            Node("archer-counting-arithmetic-at-most-two", "Inclusion-exclusion at the triple cutoff", "length_at_most_two",
                "For n at least two, add the identity word to two side counts of (n - 1)^2 / 4 each and subtract their overlap n - 2. The resulting expression is 1 + ((n - 2)^2 + 1) / 2.", DescribeRole.Theorem),
            Node("archer-counting-arithmetic-four-denominator", "Combining the quadruple correction terms", "length_four_denominator",
                "For n at least three, 2 * (n^2 / 4) + (3 * (n - 2) + 1) / 2 + 1 equals 2n + C(n - 1, 2) + (n - 3). The binomial term is the difference between C(n, 3) and C(n - 1, 3) by Pascal's identity.", DescribeRole.Theorem),
            Node("archer-counting-arithmetic-four-add-back", "Adding back the quadruple terms", "length_four_add_back",
                "For n at least three, form the union count by taking twice the side count 2^(n - 2) - n^2 / 4 and subtracting the overlap C(n - 1, 3) - (n - 3). Adding 2 * (n^2 / 4) + C(n - 1, 3) to this union count gives 2^(n - 1) + (n - 3). Bounds from the binomial sum justify the subtractions.", DescribeRole.Theorem),
            Node("archer-counting-arithmetic-k-four", "Closed form at the quadruple cutoff", "k_four",
                "For n at least three, subtract the quadruple-containment union count from 2^n + 1 - (2n + C(n, 3)). The result is 2^(n - 1) - (3 * (n - 2) + 1) / 2. Here the union count is twice the side count 2^(n - 2) - n^2 / 4, less the overlap C(n - 1, 3) - (n - 3).", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
