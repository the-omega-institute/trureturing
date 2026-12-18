using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class MicrocanonicalCapDependenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact independent-trial obstruction for conditioned cap counts",
        H("An exact independent-trial obstruction for conditioned cap counts"), Blocks(
            Describe.Lean(DescribeId.Create("diamond-microcanonical-through-diagonal"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MicrocanonicalCapDependence.normalized_through_low_diagonal"),
                H("The residual-five and residual-ten coefficients are exact"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized through convolution has a single deficit-five contribution and two types of deficit-ten contributions: two fives, or permutations of three, three, and four."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-microcanonical-ratios"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MicrocanonicalCapDependence.literal_top_ratios"),
                H("Cancel the common falling factorial in the top coefficient ratios"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The third-highest coefficient retains an additional term proportional to m−2. It vanishes at m=2 and is positive when m>2."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-microcanonical-independent-obstruction"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MicrocanonicalCapDependence.no_independent_cap_count"),
                H("The literal ratios cannot come from independent trials"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For independent, possibly unequal Bernoulli factors, the upper coefficient ratios are the first two elementary symmetric sums of the failure odds. The exact ratios from the conditioned cap table violate their Cauchy bound for the supported interior diagonals with 4 ≤ k < n."))), DescribeRole.Theorem))));
}
