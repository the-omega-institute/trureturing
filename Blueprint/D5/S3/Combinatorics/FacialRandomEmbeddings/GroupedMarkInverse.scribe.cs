using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class GroupedMarkInverseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact grouped physical mark inverse", H("Exact grouped physical mark inverse"), Blocks(
            Describe.Lean(DescribeId.Create("actual-grouped-left-inverse"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_left_inverse"),
                H("Exact physical grouped Möbius inverse"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Positive grouped union weights on every feasible mask give the actual square conditional group channel a signed subset inverse. Intervals consist of all feasible through masks, not only one-draw observed supports."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-grouped-square-column-sum"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_square_column_sum"),
                H("Normalization on feasible grouped unions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive-length group, every incompatible or infeasible union has zero mass. Restricting the actual union law to feasible masks preserves the column normalization."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-grouped-inverse-column-sum"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_inverse_column_sum"),
                H("Signed inverse preserves total probability mass"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact inverse of the actual square stochastic group law has unit column sums; the difference of any two inverse columns therefore has zero total mass."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-grouped-inverse-column-norm"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_inverse_column_norm"),
                H("Exact grouped inverse absolute column norm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The inverse column absolute sum is the sum of the powered conditional true weights over feasible subsets, divided by the actual positive union-history weight."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-grouped-adjacent-column-distance"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_adjacent_column_distance"),
                H("Exact adjacent-size inverse separation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Inverse columns of adjacent cardinalities have opposite signs on their common nonzero support. Their exact absolute separation equals the sum of their absolute column norms; asymptotic conditioning and normalized Jordan extremizers remain separate written results."))), DescribeRole.Theorem))));
}
