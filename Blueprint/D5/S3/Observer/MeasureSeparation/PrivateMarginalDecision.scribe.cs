using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.MeasureSeparation;
internal sealed class PrivateMarginalDecisionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict affine-risk obstruction on the four-bit marginal decision cube",
        H("Dominant convolution and exact affine inversion"), Blocks(
            Describe.Lean(DescribeId.Create("convolution-affine"),
                DeclarationHandle.Create("D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.convolution_affine"),
                H("Nearest-neighbor convolution preserves affine Boolean functions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the literal four-bit cube the constant and four coordinate coefficients transform explicitly. The constant mixes with the four neighbor weights; each coordinate coefficient is multiplied by one plus the total weight minus twice its own weight."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("convolution-injective"),
                DeclarationHandle.Create("D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.convolution_injective"),
                H("Strict diagonal dominance makes the finite convolution injective"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For four nonnegative neighbor weights whose sum is smaller than one, maximize the absolute difference of two fields on the finite cube. Equal convolutions imply that this maximum is at most itself times the weight sum. The fields must coincide."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("affine-preimage"),
                DeclarationHandle.Create("D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.affine_of_convolution_affine"),
                H("An affine convolution forces the original field to be affine"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the same strict dominance hypotheses, every affine coefficient has an explicit inverse with positive denominator. By the injectivity theorem, any field whose convolution is affine equals this affine preimage."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singleton-affine-mass-impossible"),
                DeclarationHandle.Create("D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.singleton_affine_risk_impossible"),
                H("No normalized majority law can satisfy the singleton-minority affine Bayes face"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the actual finite probability Law of AdditiveMarginalFidelity. If its mass vanishes at zero and at each of the four singleton words, and convolving its mass minus one seventh of the point mass at zero gives an affine field with a strictly dominant kernel, the affine preimage is forced by those five values. Its mass correction sums to seventeen sevenths, contradicting normalization. This is the exact algebraic core of the private versus shared four-bit risk obstruction; the reduction from arbitrary private strategies to these hypotheses and the full quantitative separation are written proofs, not claims of this Lean endpoint."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("approximate-affine-mass-impossible"),
                DeclarationHandle.Create("D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.approximate_affine_mass_impossible"),
                H("The corner-to-mass obstruction has a positive uniform tolerance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("No such normalized law minus the point-mass correction can lie within one hundredth uniformly of any affine field. The sum of an affine field is determined exactly by its five corner values; the forced zero values would give too much mass even allowing that tolerance."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-adjacent-affine-gap"),
                DeclarationHandle.Create("D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.two_adjacent_affine_gap"),
                H("The two-adjacent minority affine coefficient pattern has an exact gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The written two-adjacent minority Bayes-face reduction yields one zero and three one-eighth singleton error coefficients. Their average at the specified marginal rates is short of the shared-optimal value twenty-three over four hundred forty-eight by exactly one over two hundred twenty-four."))), DescribeRole.Theorem))));
}
