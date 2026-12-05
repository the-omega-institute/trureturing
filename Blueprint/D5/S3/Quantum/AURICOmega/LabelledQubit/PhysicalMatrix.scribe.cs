using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class PhysicalMatrixDocument : IScribeDocumentDefinition
{
    private const string Request = "https://github.com/the-omega-institute/trureturing-requests/issues/1639";
    private const string Module = "D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six labelled single-sheet qubit families have concrete real four-dimensional densities and a common matrix interpretation of the critical Bloch beat.",
        H("Real single-sheet density matrices"),
        Blocks(
            Paragraph(Text("The quaternion coordinates are ordered as 1, i, j, k. Each of three row families fixes a left imaginary unit, and each of three column families fixes a right imaginary unit. In each family the three vertex frames label the remaining cells. The observable for a cell (a, b) is the real matrix of quaternion multiplication q ↦ a q b. Each density is one quarter of the identity plus one quarter of the signed sum of its three observables. See the mathematical specification in request " + Request + ".")),
            Fact("coefficients", "coefficientMatrix_density", "Recovery of all nine coefficients",
                "For every family, real signed amplitude vector and cell, the trace of the density times that cell's observable equals the sum over the three frame labels of their amplitudes when their family cell matches the queried cell, with zero contributions elsewhere. The quaternion trace pairing gives four for matching cells and zero for distinct cells."),
            Fact("family-cell", "coefficientMatrix_density_cell", "Recovery at a family cell",
                "For every family, real amplitude vector and frame label, the coefficient at the corresponding cell is that label's signed amplitude. The three cells of each family are distinct."),
            Fact("trace", "density_trace", "Unit trace",
                "Every density in every family has trace one for all signed amplitudes. Each of the three observables is traceless, and the identity has trace four."),
            Fact("purity", "density_purity", "Trace purity",
                "For every family and signed amplitude vector, the trace of the square of the density equals the population purity. Its value is one quarter of one plus the sum of the squared amplitudes. The three observables square to the identity and anticommute in pairs."),
            Fact("frame", "vertexFrame_orthonormal", "Orthogonal vertex frames",
                "For each of the three vertex frames, the transpose of its matrix times the matrix is the identity. The calculation is checked on the rational frame entries before casting to the reals."),
            Fact("dephase", "frameDephase_density", "Matrix dephasing in a vertex frame",
                "For every real retention factor, acting frame, family and signed amplitude vector, frame dephasing of the density gives the density with the acting component retained and the other two components multiplied by that factor. In frame coordinates the operation retains the diagonal and multiplies off-diagonal entries by the factor."),
            Fact("beat", "physical_blochBeat", "Matrix realization of the critical beat",
                "For every acting frame, family and real amplitude vector, dephasing the density at retention one over the square root of eight, then squaring the real four-by-four matrix and dividing by the trace of the square, yields the density of the signed critical Bloch update."),
            Fact("hermitian", "density_isHermitian", "Real symmetry",
                "Every density is Hermitian over the reals for all families and signed amplitudes. This follows from the symmetry of the quaternion observables."),
            Fact("spectrum", "density_charpoly", "Characteristic polynomial at positive radius",
                "For every family and amplitude vector with positive radius R, where R is the square root of the sum of squared amplitudes, the characteristic polynomial is the product of the squares of the two monic linear factors with roots (1 + R)/4 and (1 − R)/4. The quadratic identity for the signed observable sum restricts the eigenvalues to these two roots, and unit trace forces multiplicity two at each root."),
            Fact("positivity", "density_posSemidef_iff", "Positive semidefiniteness on the Bloch ball",
                "For every family and real amplitude vector, the density is positive semidefinite exactly when its squared populations are physical. Those populations are automatically nonnegative, so the condition is that the sum of squared amplitudes is at most one. The quadratic eigenvalue identity and trace also apply at zero radius."))));

    private static DocumentBlock Fact(string id, string name, string heading, string statement) =>
        Describe.Lean(DescribeId.Create("physical-matrix-" + id),
            DeclarationHandle.Create(Module + "." + name), H(heading), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
