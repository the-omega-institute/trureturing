using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Abundancy;

internal sealed class ReducedProgressionMeanDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Abundancy/ReducedProgressionMean.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An upper bound on mean abundancy in a finite reduced arithmetic progression.",
        H("A divisor-ratio mean bound in a reduced progression"),
        Blocks(
            Describe.Lean(DescribeId.Create("finite-progression-sum"),
                DeclarationHandle.Create(Prefix + "divisor_ratio_sum_le"),
                H("Count each divisor in its residue class"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Let a be positive and coprime to b. Suppose a+bi is at most Y for every integer i from 0 through N-1. The sum of the divisor ratios σ(a+bi)/(a+bi) is at most N times the sum of 1/d² over 1≤d≤Y, plus the sum of 1/d over the same interval. If d divides one term, d is coprime to b and every other hit lies in the same index class modulo d. Counting at most N/d+1 hits and summing with weight 1/d yields the estimate.")))),
            Describe.Lean(DescribeId.Create("small-progression-term"),
                DeclarationHandle.Create(Prefix + "exists_divisor_ratio_lt_two"),
                H("A term with divisor ratio below two"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "When the upper bound on the sum is strictly below 2N, at least one index i<N gives σ(a+bi)/(a+bi)<2. This supplies the small-divisor-ratio half of the arithmetic construction comparing two base-64 children of a common Robin address.")))))));
}
