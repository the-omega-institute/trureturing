using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class NativeMatrixLawDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dephasing in the observed frame followed by trace-normalized squaring carries each signed Bloch preparation to the density of its next signed vector.",
        H("Closure of the co-moving matrix families"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("matrixorbit-closed"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw.matrixOrbit_closed"),
                H("Positivity and trace at every finite time"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each row sequence, each of the six families and each initial vector of squared radius at most one, every matrix iterate is the prepared density of the signed vector at that time. The vector stays in the ball and the density stays positive semidefinite with trace one. This includes the center and the boundary."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-matrix-purity"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw.native_matrix_purity"),
                H("Critical trace purity from native addresses"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any prior inverse frame and any fixed nonzero vector in the ball, almost surely under the independent uniform addresses all six families stay positive semidefinite with unit trace. The trace of the squared co-moving density has lower limit one quarter, upper limit one half and time mean tending to one quarter."))), DescribeRole.Theorem))));
}
