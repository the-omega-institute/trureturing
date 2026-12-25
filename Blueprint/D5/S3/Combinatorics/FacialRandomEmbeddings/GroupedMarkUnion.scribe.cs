using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class GroupedMarkUnionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual fixed-excess groups with a shared physical mask",
        H("Actual fixed-excess groups with a shared physical mask"), Blocks(
            Describe.Lean(DescribeId.Create("true-weight-pos"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.trueWeight_pos"),
                H("Positive physical true-mask coefficient weight"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existing positive true-mask normalizer is exposed without changing its statement or proof, enabling exact decision-theory prior normalization."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("history-weight-pos"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.historyWeight_pos"),
                H("Positive physical support-history coefficient weight"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existing proof is unchanged. Summing these positive history weights supplies nonnegative physical union weights for the exact guessing decoder."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-grouped-history-likelihood"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_history_likelihood"),
                H("Exactly factored grouped support history"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying actual frozen fixed-excess conditional support likelihoods with one shared through mask gives a single union containment condition, times a product of source support coefficients divided by the true mask normalizer to the group size. Resampling the mask per observation is a different experiment."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-grouped-union-likelihood"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_likelihood"),
                H("Exact union probability"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Summing the literal support-history likelihood over its exact union fibre yields a diagonally weighted subset-incidence operator."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-grouped-union-common-lift"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_common_lift"),
                H("Exact common union-to-history lift"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalizing the positive source support weights within the observed union fibre reconstructs each full support-history likelihood, with a kernel independent of the shared latent through mask."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-grouped-union-column-sum"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_column_sum"),
                H("Exact grouped union normalization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The grouped union law is normalized by partitioning the support histories and consuming the actual previous one-draw column normalization."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-grouped-union-rank-nullity"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_rank_nullity"),
                H("Exact rank and nullity on feasible observable unions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual matrix restricted to positive union coefficients on feasible through sets has independent rows by its positive diagonal subset-incidence minor. Kernel dimension is the difference between the feasible through and observed union cardinalities. The full support-size classification, minimum identifying group size and missing-union explicit inverse columns remain separate independently reviewed mathematics."))), DescribeRole.Theorem))));
}
