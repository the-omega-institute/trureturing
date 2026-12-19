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
                Blocks(Paragraph(Text("With a nonzero normalization factor, this is the exact pair test in the exchangeable degree-two cap law."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-two-cap-bounded-pair-box-optimum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.finite_box_pair_dominated"),
                H("One mixture of the two endpoints optimizes the sign test over all finite weights"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take nonnegative finite mixture weights summing to one, with fields in [l,h], 0 ≤ l < h, B,E ≥ 0 and D > 0. At fixed second moment minimize the mean, then clip a quadratic vertex to the squared field interval. This maximizes the sign numerator."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-two-cap-bounded-block-box-optimum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization.block_box_critical_test"),
                H("The singleton-complement test also has one sharp endpoint optimizer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 0 ≤ l < h, B ≥ 0 and E > 0, the block criterion tests the scalar sign. The score is linear in second moment at fixed mean and concave on the endpoint chord. An endpoint mixture attains the bound via a separate theorem."))), DescribeRole.Theorem),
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
