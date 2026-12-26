using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class MarkObservationRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "MarkObservationRank",
        H("MarkObservationRank"), Blocks(
            Describe.Lean(DescribeId.Create("actual-matrix-coefficient"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_coefficient"),
                H("Actual likelihood subset matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual pinned physical mark-support likelihood is a positively row-and-column scaled inclusion matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-rows-independent"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_rows_independent"),
                H("Actual observation rows independent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Evaluation at the feasible true-through column equal to each observation support gives full row independence by finite subset induction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-rank-nullity"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_rank_nullity"),
                H("Actual rank and nullity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact physical observation matrix has full row rank and nullity equal to the difference of feasible input and observation cardinalities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-missing-support-rank-loss"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_missing_support_rank_loss"),
                H("Missing support gives rank loss"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any feasible mask absent as an observation support forces a positive kernel dimension."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-matrix-column-sum"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_column_sum"),
                H("Actual conditional probability normalization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every actual fixed-excess through-mask column sums to one over the feasible physical observation supports."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-indistinguishable-signed-law"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_indistinguishable_signed_law"),
                H("Actual invisible signed mask law"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A missing support produces a nonzero zero-total input law with vanishing real physical mark-support readout."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-matrix-injective-iff"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_injective_iff"),
                H("Exact physical projection injectivity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual fixed-excess mark-support probability map is injective exactly when every feasible through set itself occurs as an observation support."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-indistinguishable-probabilities"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_indistinguishable_probabilities"),
                H("Actual disjoint indistinguishable probability laws"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Noninjective actual mark observation admits two disjoint normalized mask laws at total variation one with identical observed support laws. The full-mark common lifting proof remains separate mathematical work."))), DescribeRole.Theorem))));
}
