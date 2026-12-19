using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class ConditionedCapExternalFieldsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict two-site conditional attraction in the diamond cap sector",
        H("Strict two-site conditional attraction in the diamond cap sector"), Blocks(
            Paragraph(Text("The existing literal pinned-mask count and the frozen count discriminant give the two-site conditional response with all other residual cap sites forbidden. Write A, B and C for the three exact mask weights. The four weighted cells are A, yB, xB, xyC and the determinant is xy(AC−B²), strictly positive for m≥3 and x,y>0, with equality at m=2. This uses DiamondCapLabelledDeficit.literalPinnedMask_deficitTen and ConditionedCapPairDependence.diagonal_discriminant_negative.")),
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
