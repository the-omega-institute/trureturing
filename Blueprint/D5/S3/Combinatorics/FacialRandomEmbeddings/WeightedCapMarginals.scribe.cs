using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class WeightedCapMarginalsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact weighted cap marginals without extra pins",
        H("Exact weighted cap marginals without extra pins"), Blocks(
            Describe.Lean(DescribeId.Create("diamond-weighted-cap-determinant"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/WeightedCapMarginals.weighted_cell_det"),
                H("The exact determinant depends only on two field moments"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The degree-two recurrence sums the other cap labels instead of fixing them."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-weighted-cap-low-box"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/WeightedCapMarginals.exact_covariance_positive_low_activities"),
                H("Normalized pair covariance is positive throughout a heterogeneous activity box"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("There is at least one unmeasured site and every unmeasured rational activity lies in [0,3/4]. Both target activities are strictly positive, and the positive normalizer equals the four-cell sum. The physical rotation sampler attachment remains written."))), DescribeRole.Theorem))));
}
