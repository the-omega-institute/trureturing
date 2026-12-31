using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;
internal sealed class RationalCPOrderSixProtectedDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "RationalCPOrderSixProtected", H("Protected copositive and matrix factorization interfaces"), Blocks(
            Paragraph(Text("The complete order-six arithmetic obstruction is attached to the protected Copositive predicate and actual finite matrices. The literal matrix is positive definite, strictly positive and has an ordinary real nonnegative factor, but no finite rational nonnegative factor.")),
            Describe.Lean(DescribeId.Create("protected-copositive"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixProtected.protected_copositive"),
                H("Actual protected COP predicate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact matrix satisfies the protected symmetric nonnegative orthant definition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-real-factor"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixProtected.actual_real_factor"),
                H("Actual real matrix factor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal matrix is B times its transpose for an entrywise nonnegative real matrix with twelve columns."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-no-rational-factor"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixProtected.actual_no_rational_factor"),
                H("No rational matrix factor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual rational matrix cannot equal B times its transpose for any finite-width entrywise nonnegative rational matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("witness-entry-pos"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixProtected.witness_entry_pos"),
                H("Strictly positive integer entries"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All thirty-six literal entries are positive."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("protected-exposure"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixProtected.protected_exposure"),
                H("Zero exposed pairing"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual COP matrix has exactly zero pairing with the literal real matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exposure-nonzero"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixProtected.exposure_nonzero"),
                H("Nontrivial exposure"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected exposed copositive matrix is nonzero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("inverse-identity"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixProtected.inverse_identity"),
                H("Exact verified inverse"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An explicit rational inverse is attached to the actual real matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("witness-pos-def"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixProtected.witness_posDef"),
                H("Actual positive definiteness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal real matrix is positive definite, hence has rank six."))), DescribeRole.Theorem)
        )));
}
