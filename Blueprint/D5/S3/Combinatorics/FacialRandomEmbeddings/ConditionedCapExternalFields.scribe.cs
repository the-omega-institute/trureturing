using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class ConditionedCapExternalFieldsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict two-site conditional attraction in the diamond cap sector",
        H("Strict two-site conditional attraction in the diamond cap sector"), Blocks(
            Paragraph(Text("Fix at least two retained cap pins, m≥2 residual sites and residual deficit ten. The frozen literal pinned-mask census, after cancelling its common positive factor, gives the zero-, one- and two-cap mask weights A=m(m−1)(128m−158), B=252(m−1), C=324. With every other residual cap forbidden, the four weighted cells are A, yB, xB, xyC. Expanding AC−B² gives 324(m−1)(m−2)(128m−98), and multiplying by xy proves strict conditional attraction for m≥3 and x,y>0 with equality at m=2. The literal counts are supplied by DiamondCapLabelledDeficit.literalPinnedMask_deficitTen.")),
            Describe.Lean(DescribeId.Create("diamond-refined-cap-attraction-threshold-graph"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields.count_positive_pair_threshold"),
                H("The determinant-positive pairs form a threshold graph"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Allow arbitrary nonnegative rational activities on all sites. Among sites with strictly positive activities, the sign of the shifted complementary field determines the determinant. Zero-activity vertices are isolated in the determinant-positive graph. The Lean threshold assertion is for the complementary-loss relation, whose induced graphs have an isolated or universal vertex."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-original-pin-three-site-or"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields.pinned_disjoint_or_formula"),
                H("Three sites detect dependence without any extra non-cap pins"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With the original k-2 cap pins and residual deficit ten, the family has at most two caps. The specified-site marginals give an exact singleton-versus-two-site-OR covariance. The probabilistic inclusion-exclusion link is written separately."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-original-pin-three-site-positive"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields.pinned_disjoint_or_positive"),
                H("The singleton-versus-OR witness is strictly positive for every m at least three"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("It stays strictly positive even where singleton-pair covariance is negative or zero. This scopes to the exchangeable pinned transfer model, not an arbitrary graph sampler."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-original-pin-full-block-score"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields.full_or_partition_formula"),
                H("For a full partition the disjoint-block OR covariance depends only on the product of its sizes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The native identity writes the normalized covariance as a quadratic polynomial of that product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-original-pin-balanced-or"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields.full_or_score_increases"),
                H("Balancing the block sizes increases the normalized full-partition score"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The polynomial is strictly increasing through the feasible size-product bound. The layer-cake reduction from arbitrary increasing observables and enlargement to a partition are written; this endpoint is the exact scalar inequality."))), DescribeRole.Theorem))));
}
