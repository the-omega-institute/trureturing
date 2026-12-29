using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.TwirledThreshold;

internal sealed class RotatedPetzProjectionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzProjection.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complementary-state Hilbert-Schmidt projection residuals prove that rotated Petz fidelities are at most one and satisfy 1 - f_t <= (1 + t^2) (1 - f_0).",
        H("Complementary projection residuals and the quadratic infidelity bound"),
        Blocks(
            Entry("twirled-rotated-fidelity-le-one", "rotatedPetz_fidelity_le_one",
                "Upper bound by one",
                "For every trace-preserving Kraus family K, finite-dimensional density state sigma, and real t, the rotated Petz squared entanglement fidelity satisfies f_t <= 1, because f_t <= f_0 and 1 - f_0 equals a squared Hilbert-Schmidt projection residual."),
            Entry("twirled-one-sub-rotated-le", "one_sub_rotatedPetz_le_one_add_sq",
                "Universal quadratic infidelity bound for fixed rotations",
                "For every finite-dimensional density state sigma, trace-preserving Kraus family K, and real t, 1 - f_t <= (1 + t^2) (1 - f_0), uniformly in all input, output, and Kraus dimensions. Forming the complementary Stinespring state tau_RE = X X* and applying rectangular Gram power transport expresses 1 - f_t as the squared Hilbert-Schmidt distance from tau_RE^(conj(rotExp t)) to the product subspace spanned by (R^T)^(conj(rotExp t)) tensor Y. At t = 0 this orthogonal projection K_0 is positive semidefinite, and applying the spectral Hilbert-Schmidt Lipschitz bound for x -> x^(1 - i t) to sqrt(tau_RE) and K_0 yields the factor 1 + t^2."))));

    private static DocumentBlock Entry(string id, string selector, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + selector),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem);
}
