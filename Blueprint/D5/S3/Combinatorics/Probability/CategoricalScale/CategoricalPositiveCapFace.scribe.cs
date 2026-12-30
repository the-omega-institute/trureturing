using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalPositiveCapFaceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalPositiveCapFace", H("Actual positive-cap face and full-free-span equivalence"), Blocks(
            Describe.Lean(DescribeId.Create("actual-full-real-free-span-all-free"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_full_real_free_span_all_free"),
                H("Real free-span surjectivity forbids a forced positive-cap coordinate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start from the protected simultaneous strict-free point. A real solution in free columns cancels one inward endpoint displacement; an explicit positive small step from the finite minimum of all free-coordinate slacks and the moved cap preserves every actual box constraint. This contradicts forcedness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-full-integral-free-span-real-surj"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_full_integral_free_span_real_surj"),
                H("Full integral free rank implies real onto free image"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the actual integral free-image factorization. At full rank the square image-basis determinant is nonzero over the rationals and hence over the reals, and the own-image onto factor descends to real surjectivity. The integral image need not itself be saturated in this intermediate theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-positive-cap-full-rank-iff-all-free"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_positive_cap_full_rank_iff_all_free"),
                H("Exact full-rank and no-forced-coordinate equivalence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an onto integral row map with a nonempty box and every cap positive, actual free-image rank equals original row rank if and only if every coordinate is free. The converse uses the literal actual column partition, with empty forced contribution."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-positive-cap-zero-codimension-zero-forced"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_positive_cap_zero_codimension_zero_forced"),
                H("Zero codimension gives zero forced count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This is the actual positive-cap geometric edge case of the defect/period compatibility classification. Zero caps are excluded here, because they can fix coordinates even when the remaining free columns span the entire row space."))), DescribeRole.Theorem)
        )));
}
