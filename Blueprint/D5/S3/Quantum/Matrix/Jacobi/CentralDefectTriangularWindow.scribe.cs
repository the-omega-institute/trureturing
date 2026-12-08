using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Jacobi;

internal sealed class CentralDefectTriangularWindowDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Triangular endpoint average on the central-defect path",
        H("Triangular endpoint average on the central-defect path"),
        Blocks(
            Item("reflected_triangular_average", "Reflected matrix transition",
                "For a finite real symmetric matrix with involutive reflection symmetry and with |λᵢ−λⱼ| ≥ δ > 0 for every two distinct eigenvalue indices i and j, the triangular mean squared norm of the actual matrix exponential entry between a coordinate and its reflection is at least (1−ε) divided by the dimension when ε > 0 and T ≥ π/(δ√ε). Real orthonormal eigenvectors supply coefficients with unit total absolute weight. Cauchy–Schwarz bounds the sum of their squares below by the reciprocal dimension.", DescribeRole.Theorem),
            Item("triangular_matrix_coefficient_sharp", "Sharpness for distinct coordinate states",
                "For every C < π² there is an even-dimensional real symmetric matrix with simple spectrum 0, …, 2m−1 and distinct departure and arrival coordinates. For the normalized real eigenvector products, their squared sum D is 1/(2m). At T = π the triangular mean M of the actual squared transition amplitude satisfies π²(D−M) > CD. Complete the constant and alternating unit rows to an orthogonal matrix and conjugate the diagonal of the spectrum. The squared residue weight and the modal triangular mean both scale by 1/(2m)².", DescribeRole.Theorem),
            Item("central_defect_triangular_average", "Central square-root-two weighted path",
                "The fixed path with 2(n+1) sites and central square-root-two edge has actual positive spectral gap δ at least (2√2/(1+√2)²)/(n+1)³. For ε > 0 and T ≥ π/(δ√ε) the triangular mean of the squared modulus of the actual complex matrix exponential entry from the first to last site is at least (1−ε)/(2(n+1)).", DescribeRole.Theorem)
        )));

    private static DocumentBlock Item(string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);
}
