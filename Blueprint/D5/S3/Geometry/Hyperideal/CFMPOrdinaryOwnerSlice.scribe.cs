using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal;
internal sealed class CFMPOrdinaryOwnerSliceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPOrdinaryOwnerSlice", H("Exact ordinary coordinate slice and derivative certificate"), Blocks(
            Describe.Lean(DescribeId.Create("opposite-square-identity"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/CFMPOrdinaryOwnerSlice.opposite_square_identity"),
                H("opposite square identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual Gram determinant is the difference of a squared affine coordinate and the adjacent discriminant product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-slice-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/CFMPOrdinaryOwnerSlice.ordinary_slice_iff"),
                H("ordinary slice iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive opposite discriminant data, negative determinant is equivalent to membership in the exact radical interval."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-slice-convex"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/CFMPOrdinaryOwnerSlice.ordinary_slice_convex"),
                H("ordinary slice convex"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The single-coordinate negative determinant region is convex."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("derivative-polynomial-identity"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/CFMPOrdinaryOwnerSlice.derivative_polynomial_identity"),
                H("derivative polynomial identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The differentiable numerator certificate admits the exact quartic coefficient expansion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("derivative-positive-on-nonnegative-branch"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/CFMPOrdinaryOwnerSlice.derivative_positive_on_nonnegative_branch"),
                H("derivative positive on nonnegative branch"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The signed quartic is positive at positive displacement under the given coefficient inequalities."))), DescribeRole.Theorem)
        )));
}
