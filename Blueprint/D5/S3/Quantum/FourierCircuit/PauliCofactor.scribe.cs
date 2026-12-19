using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class PauliCofactorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cofactor square and signed Pauli determinant",
        H("Cofactor square and signed Pauli determinant"), Blocks(
            Describe.Lean(DescribeId.Create("pauli-square-cofactor"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/PauliCofactor.pauli_square_cofactor"),
                H("The literal Pauli square retains the oriented cofactor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In lexicographic two-qubit order and the same ordered X, Y, Z axes on both sides, the cofactor term is the cofactor matrix, not its transpose. The square is the norm term minus twice that Pauli tensor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-shifted-determinant"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/PauliCofactor.shifted_det"),
                H("The exact shifted determinant retains the determinant sign"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual four-dimensional determinant is a quartic with three potentially signed coefficients. Swapping the sign of the real three-by-three determinant need not preserve positivity, even at fixed singular values."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-split-sign-gate"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/PauliCofactor.split_gate"),
                H("The three coefficient tests characterize nonnegative real factors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Once the real linear factors of the determinant are supplied, all their shifts are nonnegative exactly when the three coefficients are nonnegative. With zero determinant of the original real matrix, the test reduces to the two rank-two inequalities. This source does not formalize spectral factor extraction or classify all physical six-dimensional inputs."))), DescribeRole.Theorem))));
}
