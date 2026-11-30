using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class NormalizedGaussianFourthMomentDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized Gaussian joint fourth moments", H("Normalized Gaussian joint fourth moments"), Blocks(
            Describe.Lean(
                DescribeId.Create("ddvv-normalized-gaussian-fourth-moment-direction"), DeclarationHandle.Create(Owner + "direction"),
                H("Radial direction"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For every vector x in a finite-dimensional real inner product space, direction x is the inverse of its norm multiplied by x. At x = 0 the value is zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-normalized-gaussian-fourth-moment-fourth"), DeclarationHandle.Create(Owner + "fourth"),
                H("Four directional moment"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For four vectors a, b, c and d in the same finite-dimensional real inner product space, the fourth moment is the integral against the standard Gaussian law of the product of their four real inner products with the radial direction."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-normalized-gaussian-fourth-moment-integrable-four"), DeclarationHandle.Create(Owner + "integrable_four"),
                H("Integrability of four normalized coordinates"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For every four vectors a, b, c and d, the product defining fourth is integrable under the actual standard Gaussian measure. The radial direction has norm at most one and Cauchy–Schwarz bounds the product by the product of the four vector norms."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-normalized-gaussian-fourth-moment-fourth-orthonormal"), DeclarationHandle.Create(Owner + "fourth_orthonormal"),
                H("The three pairings"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For any orthonormal basis b indexed by a nonempty finite type I, with decidable equality on I, and every i, j, k and l in I, the fourth moment of b i, b j, b k, b l is the sum of indicators of i=j and k=l, i=k and j=l, and i=l and j=k, divided by N(N+2), with N the cardinality of I. Orthogonal invariance follows from stdGaussian_map. Householder reflection transfers directional fourth moments at equal norms, and the sum and difference of two orthonormal directions give the fourth-power expansion. Parseval and the zero Gaussian mass of the origin determine the coefficient. The argument includes dimension one."))),
                DescribeRole.Theorem))));
}
