using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumChannels;

internal sealed class SinghUnitalQubitEllipsoidOptimalityDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/singh2026ellipsoid");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The maximally mixed qubit state minimizes the weighted ellipsoid bound for every unital qubit channel.",
        H("Unital qubit weighted ellipsoid optimality"),
        Blocks(
            Def("singh-qubit-matrix", "QubitMatrix", "Complex two-by-two qubit operator space",
                "Complex two-by-two matrices representing linear operators on a single qubit."),
            Def("singh-channel", "Channel", "Qubit quantum channels",
                "Completely positive trace-preserving linear maps from two-by-two complex matrices to two-by-two complex matrices."),
            Def("singh-reference-state", "ReferenceState", "Full-rank qubit reference states",
                "Density matrices on a single qubit whose underlying two-by-two matrix is strictly positive definite, without restricting the eigenbasis."),
            Def("singh-state-matrix", "stateMatrix", "Underlying matrix of a reference state",
                "Extracts the two-by-two complex matrix from a full-rank qubit density state."),
            Def("singh-hs-inner", "hsInner", "Real Hilbert-Schmidt pairing",
                "Takes the real part of the trace of the matrix product, agreeing with the real Hilbert-Schmidt inner product on Hermitian operators."),
            Def("singh-apply-channel", "applyChannel", "Matrix action of a qubit channel",
                "Evaluates a qubit quantum channel on a two-by-two complex matrix via the C*-matrix equivalence."),
            Def("singh-is-unital", "IsUnital", "Unitality of a qubit channel",
                "A qubit channel is unital when its matrix action fixes the two-by-two identity matrix."),
            Def("singh-pauli-hs", "pauliHS", "Normalized Pauli basis",
                "The four Hermitian Pauli matrices I, X, Y, Z scaled by one over the square root of two, forming a Hilbert-Schmidt orthonormal basis."),
            Def("singh-hs-matrix", "hsMatrix", "Pauli-basis matrix representation",
                "Matrix entries of a Hermiticity-preserving map in the normalized Pauli basis, embedded as real entries in four-by-four complex matrices."),
            Def("singh-bloch-matrix", "blochMatrix", "Three-by-three Bloch action",
                "The lower three-by-three real block of the Pauli-basis matrix of a qubit channel."),
            Def("singh-state-power", "statePower", "Functional-calculus real powers",
                "Real powers of a positive definite matrix via the continuous functional calculus."),
            Def("singh-phi", "phi", "Quarter-power whitening congruence",
                "Left and right multiplication by the minus-one-quarter power of a reference state, mapping the weighted Euclidean structure isometrically to Hilbert-Schmidt space."),
            Def("singh-weight", "weight", "Half-power weight congruence",
                "Left and right multiplication by the minus-one-half power of a reference state, defining the weighted inner product."),
            Def("singh-weighted-inner", "weightedInner", "Reference-weighted inner product",
                "The real Hilbert-Schmidt pairing of the first matrix with the weight congruence of the second."),
            Def("singh-hs-adjoint", "hsAdjoint", "Hilbert-Schmidt adjoint of a channel",
                "The Hilbert-Schmidt adjoint of a qubit channel expanded in the normalized Pauli basis."),
            Def("singh-weighted-adjoint", "weightedAdjoint", "Reference-weighted adjoint",
                "Composition of the Hilbert-Schmidt adjoint with the reference weight congruence."),
            Def("singh-bloch-singular", "blochSingular", "Sorted Bloch singular values",
                "The three decreasing singular values of the complexified three-by-three Bloch matrix of a qubit channel."),
            Def("singh-ordinary-singular", "ordinarySingular", "Ordinary channel singular-value list",
                "The four-tuple starting with one followed by the three decreasing Bloch singular values."),
            Def("singh-weighted-singular", "weightedSingular", "Reference-weighted channel singular values",
                "The four decreasing singular values of the Pauli-basis matrix of the whitened channel phi(sigma) comp N."),
            Def("singh-mixed", "mixed", "Maximally mixed qubit state",
                "One half times the two-by-two identity matrix."),
            Def("singh-log2", "log2", "Extended base-two logarithm",
                "Maps positive real numbers to their base-two logarithm in EReal and nonpositive values to bottom."),
            Def("singh-power-sum", "powerSum", "Weighted singular-value power sum",
                "Sum of the t-th powers of the four reference-weighted singular values of a channel."),
            Def("singh-state-inf", "stateInf", "Exponent infimum at fixed reference state",
                "Extended-real infimum over all strictly positive real exponents t of the base-two logarithm of the weighted power sum."),
            Def("singh-joint-inf", "jointInf", "Joint reference-state and exponent infimum",
                "Extended-real infimum of stateInf over all full-rank qubit reference states."),
            Def("singh-scaled-inf", "scaledInf", "Maximally mixed scaled-sum infimum",
                "Extended-real infimum over strictly positive t of log2(2^(t/2) * sum_a ordinarySingular(N, a)^t)."),
            Def("singh-shifted-inf", "shiftedInf", "Shifted Bloch singular-value infimum",
                "Extended-real infimum over strictly positive t of t/2 + log2(1 + s_1^t + s_2^t + s_3^t)."),
            Def("singh-claim", "claim", "Unital qubit weighted ellipsoid optimality statement",
                "Asserts for every unital qubit quantum channel that jointInf equals stateInf at the maximally mixed state, which equals scaledInf and shiftedInf."),
            Describe.Lean(
                DescribeId.Create("singh-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Maximally mixed optimality for unital qubit weighted ellipsoid bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "In the normalized Pauli basis, the qubit spin-flip adjugate X -> Tr(X) I - X is represented by the diagonal unitary matrix J = diag(1, -1, -1, -1). Because every unital trace-preserving qubit channel commutes with the spin flip, its Pauli matrix M satisfies M J = J M and has block form diag(1, T). For any full-rank trace-one qubit density state sigma, the two-by-two adjugate identity implies that the Hermitian Pauli matrix P of the quarter-power congruence satisfies P J P = c J with c = (det sigma)^(-1/2) >= 2 by AM-GM on the two eigenvalues of sigma. Multiplying yields (P M)* (J (P M) J*) = c M* M for arbitrary (including rank-deficient) M. Applying Horn weak log-majorization to this product and using unitary invariance of singular values under conjugation by J gives the power-sum bound sum_a s_a(N, sigma)^t >= c^(t/2) sum_a s_a(M)^t >= 2^(t/2) sum_a s_a(M)^t = powerSum N mixed t for every t > 0. The block structure diag(1, T) identifies sum_a s_a(M)^t with 1 + s_1^t + s_2^t + s_3^t > 0, and monotonicity of the extended base-two logarithm and infima yields jointInf N = stateInf N mixed = scaledInf N = shiftedInf N."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("singh-2026-unital-qubit-ellipsoid-optimality"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Def(string id, string selector, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + selector),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Definition);
}
