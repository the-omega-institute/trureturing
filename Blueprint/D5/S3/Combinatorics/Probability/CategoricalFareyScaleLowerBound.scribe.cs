using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalFareyScaleLowerBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareyScaleLowerBound", H("Analytic reciprocal Farey scale obstruction"), Blocks(
            Paragraph(Text("This formalizes the all-large-determinant scale lower bound used in the universal positive-box Farey spectrum. The eight consecutive reciprocal intervals near denominator B are necessary grid constraints for Farey order B when B is at least 201. The native theorem takes their exact literal cross-multiplied grid witnesses as assumptions and proves a strictly larger than three-fifths-square scale, using finite counting and exact integer gcd/lcm inequalities. No numerical enumeration of determinant bounds is used. Connecting these witnesses to the full Farey sequence and assembling the remaining terminal simplex geometry are separate results.")),
            Describe.Lean(DescribeId.Create("three-close-divisors-obstruction"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.three_close_divisors_obstruction"),
                H("Three close divisors forbid a small scale"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Three distinct divisors in the seven-integer window just below B have pairwise gcd at most six. A literal gcd/lcm product bound then contradicts a positive common multiple at most three fifths of B squared for B at least 201."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("three-repeated-neighbors"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.three_repeated_neighbors"),
                H("Eight integer witnesses force three repeated neighbors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an eight-term nondecreasing integer sequence with total spread at most four, the exact telescoping sum bounds the number of strict adjacent increases at four, forcing three distinct equal-neighbor indices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("eight-interval-scale-lower-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound.eight_interval_scale_lower_bound"),
                H("Analytic scale lower bound from eight reciprocal intervals"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume that each closed interval between successive reciprocals 1/(B−i) and 1/(B−i−1), with i from zero to seven, contains a grid point of denominator m. The exact cross-multiplied integer conditions supply the nondecreasing sequence; at any hypothesized small scale its spread is at most four. Each repeated neighbor forces divisibility by its actual shared denominator, and the three-divisor obstruction proves 5m>3B squared."))), DescribeRole.Theorem)
        )));
}
