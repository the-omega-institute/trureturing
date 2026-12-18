using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement;

internal sealed class ThreeQubitMarginalTriangleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/ThreeQubitMarginalTriangle.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/higuchisudberyszulc2003onequbitmarginals");

    private static Formula Lam(byte i) => Seq(LambdaLower, Underscore, D(i));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The smaller eigenvalues of the three one-qubit reduced density matrices of a three-qubit pure state satisfy the triangle inequalities.",
        H("Triangle law for one-qubit marginals of three-qubit pure states"),
        Blocks(
            Paragraph(Text("Let psi be a unit vector in C^2 tensor C^2 tensor C^2, written by its computational-basis "
                + "amplitudes psi(i,j,k). Each one-qubit reduced density matrix rho_s is a two-by-two Hermitian "
                + "matrix of trace one. Its smaller eigenvalue lambda_s is (1 - sqrt(1 - 4 det rho_s))/2. "
                + "The three numbers lambda_1, lambda_2 and lambda_3 obey the three triangle inequalities.")),
            Describe.Lean(DescribeId.Create("three-qubit-first-marginal"),
                DeclarationHandle.Create(Prefix + "firstMarginal"), H("First one-qubit marginal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The entry (i, i') of the first marginal is the sum over j and k of "
                    + "psi(i,j,k) times the complex conjugate of psi(i',j,k); this is the partial trace over the "
                    + "second and third qubits of the projector onto psi."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("three-qubit-second-marginal"),
                DeclarationHandle.Create(Prefix + "secondMarginal"), H("Second one-qubit marginal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The second marginal traces out the first and third qubits."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("three-qubit-third-marginal"),
                DeclarationHandle.Create(Prefix + "thirdMarginal"), H("Third one-qubit marginal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The third marginal traces out the first and second qubits."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-by-two-smaller-eigenvalue"),
                DeclarationHandle.Create(Prefix + "smallerEigenvalue"), H("Smaller eigenvalue formula"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a two-by-two complex matrix rho the number "
                    + "(1 - sqrt(1 - 4 Re det rho))/2. For a trace-one Hermitian matrix it is the smaller "
                    + "root of the characteristic polynomial, as the spectrum theorem below proves for the "
                    + "three marginals."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("three-qubit-marginal-smaller-eigenvalue-spec"),
                DeclarationHandle.Create(Prefix + "marginal_smaller_eigenvalue_spec"),
                H("The formula gives the smaller marginal eigenvalue"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every unit amplitude psi and each of its three one-qubit marginals rho, "
                    + "both lambda and 1 - lambda are zeros of det(rho - t I), and 0 <= lambda <= 1 - lambda. "
                    + "Hence lambda is the smaller eigenvalue of rho and 1 - lambda the larger one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("three-qubit-marginal-triangle"),
                DeclarationHandle.Create(Prefix + "marginal_smaller_eigenvalue_triangle"),
                H("Triangle law for the smaller marginal eigenvalues"),
                StatementSource.FromAuthor(Disp(Seq(
                    Lam(1), Leq, Lam(2), Plus, Lam(3), Comma, Sp,
                    Lam(2), Leq, Lam(3), Plus, Lam(1), Comma, Sp,
                    Lam(3), Leq, Lam(1), Plus, Lam(2)))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every complex amplitude psi with sum of |psi(i,j,k)|^2 equal to one, "
                    + "the smaller eigenvalues of the three one-qubit marginals satisfy all three triangle "
                    + "inequalities. No reality or symmetry assumption on psi is made. The proof is "
                    + "variational: 1 - lambda_1 is the maximum of the Rayleigh quotient of rho_1, attained "
                    + "by a top vector w. Applying a Lagrange identity and the Cauchy-Schwarz inequality "
                    + "to the contraction of psi with w, and the Rayleigh upper bounds for rho_2 and rho_3 at "
                    + "the induced vectors, gives 1 - lambda_1 >= 1 - lambda_2 - lambda_3. The cyclic "
                    + "relabelling of the qubits yields the other two inequalities. Higuchi, Sudbery and "
                    + "Szulc (2003), display (2), state the polygon inequalities for n qubits; this is the "
                    + "necessity direction for three qubits."))), DescribeRole.Theorem))));
}
