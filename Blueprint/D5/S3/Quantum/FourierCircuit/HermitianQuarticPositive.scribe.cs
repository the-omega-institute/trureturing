using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class HermitianQuarticPositiveDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact four-dimensional Hermitian positivity from the shifted determinant",
        H("Exact four-dimensional Hermitian positivity from the shifted determinant"), Blocks(
            Describe.Lean(DescribeId.Create("hermitian-quartic-positivity"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/HermitianQuarticPositive.positive_iff_quartic_coefficients"),
                H("A literal four-dimensional operator is PSD exactly when its real shifted determinant has nonnegative coefficients"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The theorem consumes the determinant of the original Hermitian operator rather than a supplied eigenvalue factorization. The real factors follow by evaluating its characteristic polynomial at the negative shift; dimension four cancels the sign. Nonnegative spectral values give nonnegative elementary symmetric coefficients, and a negative spectral value would create a positive root that the coefficient conditions exclude. This separates operator positivity from any Pauli-axis or eigenframe selection, and does not settle unrestricted dimension-six mutually unbiased bases."))), DescribeRole.Theorem))));
}
