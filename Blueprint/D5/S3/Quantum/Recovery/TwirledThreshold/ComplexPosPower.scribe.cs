using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.TwirledThreshold;

internal sealed class ComplexPosPowerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Supported complex spectral powers satisfy rectangular Gram transport and a uniform Hilbert-Schmidt Lipschitz bound.",
        H("Complex spectral powers and Hilbert-Schmidt Lipschitz estimate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("twirled-scalar-pos-power"),
                DeclarationHandle.Create(Prefix + "scalarPosPower"),
                H("Supported scalar complex power"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For complex z and real x, scalarPosPower z x equals exp((log x) z) for x > 0 and 0 for x <= 0."))),
                DescribeRole.Definition),
            Entry("twirled-scalar-lipschitz", "norm_scalarPosPower_sub_le",
                "Exact scalar Lipschitz inequality",
                "For every real t and nonnegative a, b, |a^(1 - i t) - b^(1 - i t)| <= sqrt(1 + t^2) |a - b|. On positive intervals the derivative has constant modulus sqrt(1 + t^2), and the zero endpoint satisfies |b^(1 - i t)| = b."),
            Describe.Lean(
                DescribeId.Create("twirled-hs-norm-sq"),
                DeclarationHandle.Create(Prefix + "hsNormSq"),
                H("Squared Hilbert-Schmidt norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The squared Hilbert-Schmidt norm of a finite complex matrix is the sum of squared moduli of its entries, equal to Re Tr(A A*) and Re Tr(A* A)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("twirled-pos-power"),
                DeclarationHandle.Create(Prefix + "posPower"),
                H("Supported matrix complex power"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a positive semidefinite complex matrix M and complex exponent z, posPower M hM z applies scalarPosPower z to the eigenvalues of M in a spectral decomposition, vanishing identically on the kernel."))),
                DescribeRole.Definition),
            Entry("twirled-gram-power-transport", "gram_power_transport",
                "Rectangular Gram power transport",
                "For every finite rectangular complex matrix X and complex exponent alpha, X (X* X)^(-alpha) X* = (X X*)^(1 - alpha). Orthonormal left singular vectors built from the positive eigenvectors of X* X diagonalize X X* with the same positive eigenvalues."),
            Entry("twirled-hs-lipschitz", "hsNormSq_posPower_one_sub_I_le",
                "Hilbert-Schmidt spectral Lipschitz estimate",
                "For any two positive semidefinite complex matrices A and B of the same dimension and every real t, ||A^(1 - i t) - B^(1 - i t)||_HS^2 <= (1 + t^2) ||A - B||_HS^2. Transforming into the eigenbases of A and B reduces the matrix difference to a weighted sum over eigenvalue pairs bounded by the scalar Lipschitz inequality."))));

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
