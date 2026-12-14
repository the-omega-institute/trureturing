using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class TwoCapPairMomentRealizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp bounded-field pair test for the two-cap count law",
        H("The sharp bounded-field pair test for the two-cap count law"), Blocks(
            Describe.Lean(DescribeId.Create("diamond-two-cap-pair-normalized-score"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.normalized_covariance"),
                H("The pair covariance has an exact two-moment sign numerator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This is the pair test in the exchangeable degree-two cap law, not the full physical embedding sampler."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-two-cap-bounded-pair-box-optimum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.finite_box_pair_dominated"),
                H("One mixture of the two endpoints optimizes the sign test over all finite weights"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("First hold the second moment fixed and minimize the mean. Then clip a single quadratic vertex to the squared field interval. This maximizes the numerator governing its sign, not the normalized value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-two-cap-bounded-block-box-optimum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.block_box_critical_test"),
                H("The singleton-complement test also has one sharp endpoint optimizer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The score is linear in second moment at fixed mean, yet becomes strictly concave on the endpoint chord. The optimizer is attained by two outer fields and detects negative association in the exchangeable cap-two model."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-two-cap-reverse-endpoint-tilt"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.reverse_endpoint_tilt"),
                H("The endpoint optimizer lifts to an ordinary mixture of normalized field laws"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two positive normalizers explicitly give the original probability weight."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-two-cap-fixed-mean-interior-pair-witness"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.cap_three_interior_rational_witness"),
                H("Fixing the mean changes the location of the worst second moment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A literal three-site rational witness has negative scores at both variance endpoints but positive score at the interior vertex."))), DescribeRole.Theorem))));
}
