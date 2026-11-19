using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuEndpointFiniteArithmeticDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.";

    private static DocumentBlock Comparison(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One-bit moment comparisons and the two-mode projection weight bound.",
        H("Finite inequalities for the signed two-mode endpoint"),
        Blocks(
            Paragraph(Text("The one-bit noise step under uniform measure has diagonal weight (1 + λ)/2 and off-diagonal weight (1 − λ)/2, where λ² = 2/3. In the two-bit comparison, the strict one-bit inequality detects a nonconstant fiber even when one coordinate is zero.")),
            Comparison("centered-moment", "bernoulli_moment_le", "Centered moment comparison",
                "For real a and b with −a ≤ b ≤ a, the cube of a⁴ + 4a²b² + 4b⁴/9 is at most the fourth power of a³ + 3ab²."),
            Comparison("centered-strictness", "bernoulli_moment_lt", "Strict comparison for unequal centered coordinates",
                "Under the same interval constraint, b ≠ 0 makes the bound strict. The difference of the two powers is at least (14/3)(a²)⁴(b²)², which is positive when b ≠ 0."),
            Comparison("one-bit-moment", "bernoulli_noise_moment_le", "One-bit noise on a nonnegative pair",
                "For λ² = 2/3 and nonnegative x and y, the cube of the output fourth moment is at most the fourth power of the input third moment. Both moments take the mean of the corresponding two powers. Setting a = (x + y)/2 and b = (x − y)/2 gives the centered comparison."),
            Comparison("one-bit-strictness", "bernoulli_noise_moment_lt", "Strict comparison for a nonconstant pair",
                "Under the same hypotheses, x ≠ y makes the cube of the output fourth moment strictly smaller than the fourth power of the input third moment."),
            Comparison("projection-weights", "rank_one_rank_two_weighted_le", "Projection weight bound",
                "Suppose 0 ≤ β ≤ α, α + β = 1, f₀ ≤ 1, f₀ + f₁ ≤ 4, 1 ≤ f₃ + f₄, 0 ≤ f₄, and the five real coordinates sum to 8. The sum with coefficients α⁴, α³β, α²β², αβ³ and β⁴ is at most α. Summation by parts uses the successive prefix upper bounds 1, 4, 7 and 8 and the exact total 8."))));
}
