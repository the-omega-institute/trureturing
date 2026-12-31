using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;
internal sealed class CP5LaurentDerivativeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CP5LaurentDerivative", H("Rank-four five-cycle Laurent derivative rational reconstruction"), Blocks(
            Paragraph(Text("The actual finite five-cycle triple-factor carrier has an exact rational first Laurent derivative. A real first-order phase slope is replaced by a rational slope modulo its rank-four kernel, and rational local Cramer ratios produce a five-term rational nonnegative weighted Gram. The geometric approach and normalized Hildebrand degeneration bounds are written separately.")),
            Describe.Lean(DescribeId.Create("rational-solution-of-real"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CP5LaurentDerivative.rational_solution_of_real"),
                H("Rational solution of a rational linear system"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A real solution to a finite rational linear system yields a rational solution by a rational-linear retraction fixing rational scalars."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exponent-consistent"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CP5LaurentDerivative.exponent_consistent"),
                H("Unique five-cycle displacement exponent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every two coordinates in an actual consecutive triple have the same Laurent displacement regardless of the containing center."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("endpoint-owner"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CP5LaurentDerivative.endpoint_owner"),
                H("Unique actual distance-two owner"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two endpoints of a consecutive triple can occur together only in that center column."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-derivative-rational"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CP5LaurentDerivative.actual_derivative_rational"),
                H("Actual Gram Laurent derivative is rational"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first Laurent derivative of the real triple-factor Gram equals the exact rational signed entry matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-derivative-system"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CP5LaurentDerivative.actual_derivative_system"),
                H("Actual first-order phase equation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first-order lifted kernel relation gives the actual rational-matrix derivative linear system."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rational-derivative-recovery"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CP5LaurentDerivative.rational_derivative_recovery"),
                H("Rational slope modulo the rank-four kernel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual derivative system has a rational slope representative, preserving every local lifted kernel equation when the real kernel is the specified line."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ray-identity"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CP5LaurentDerivative.ray_identity"),
                H("Rational local Cramer reconstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two independent local rational equations give actual rational triple-factor ratios, including the allowed zero kernel coordinate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-factor-from-kernel"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CP5LaurentDerivative.weighted_factor_from_kernel"),
                H("Exact rational weighted Gram from local kernels"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every actual positive-endpoint triple factor reconstructs a rational nonnegative weighted factor from the two rational kernel equations."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rational-weighted-from-derivative"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CP5LaurentDerivative.rational_weighted_from_derivative"),
                H("Full algebraic Laurent degeneration descent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the actual first-order limit and rank-four minor conditions established by the analytic CP5 degeneration argument, the exact rational five-cycle matrix has a rational nonnegative weighted Gram with five terms. This is the algebraic core, not a formalization of the compact limit or trigonometric estimates."))), DescribeRole.Theorem)
        )));
}
