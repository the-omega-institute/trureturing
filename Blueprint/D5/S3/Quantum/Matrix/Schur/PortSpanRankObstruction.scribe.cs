using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Schur;

internal sealed class PortSpanRankObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An invisible Hermitian direction makes residue rank ambiguous.",
        H("Incomplete observation of a Schur residue"),
        Blocks(Describe.Lean(
            DescribeId.Create("singular-residue-of-hermitian-kernel"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Matrix/Schur/PortSpanRankObstruction.exists_singular_residue_of_hermitian_kernel"),
            H("A singular residue with the observations of the identity"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let the observation be real-linear on finite complex square matrices. "
                    + "If it kills a nonzero Hermitian matrix D, then some positive semidefinite "
                    + "matrix has zero determinant and the same observation as the identity.")),
                Paragraph(Text(
                    "Choose a nonzero eigenvalue of D with maximum absolute value. Dividing "
                    + "D by this eigenvalue and subtracting the quotient from the identity "
                    + "gives eigenvalues in the interval from zero to two, including zero. "
                    + "The observation stays fixed along this line.")),
                Paragraph(Text(
                    "For a common zero pole with zero visible block, the response is the "
                    + "residue divided by the clock. The Hermitian residue space on d ports "
                    + "has real dimension d squared. Fewer independent real linear readings "
                    + "therefore leave a kernel direction. Common positive scaling and "
                    + "rank-sized Gram factors realize both residues with strict contraction."))),
            DescribeRole.Theorem)),
        []));
}
