using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class CoordinateTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A source coordinate change carries the actual modulus and every paired full test together.",
        H("Full unitary coordinate transport"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-actual-unitary-modulus-transport"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/CoordinateTransport.quadraticModulus_conjugate"),
            H("The original quadratic modulus transforms by the same unitary"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For every finite complex square index "
                + "type, every unitary U and every complex original A, "
                + "Q(U A U*)=U Q(A) U*. The equality uses the actual "
                + "quadratic modulus, including zero and singular A. "
                + "The companion trace-test identity carries the ENTIRE "
                + "test by the inverse conjugation: "
                + "Tr(E U H U*)=Tr((U* E U) H). Hermitian matrices "
                + "remain Hermitian under this same transformation. "
                + "No old scalar support, coupling component or price "
                + "is kept independently fixed while its carrier changes. "
                + "These are coordinate identities; they assert neither "
                + "global price validity nor an all-p norm bound."))),
            DescribeRole.Theorem))));
}
