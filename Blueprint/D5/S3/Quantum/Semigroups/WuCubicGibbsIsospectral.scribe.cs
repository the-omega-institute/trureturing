using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuCubicGibbsIsospectralDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuCubicGibbsIsospectral.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp cubic entropy-squared coercivity on the two-mode Gibbs isospectral orbit.",
        H("Cubic deficit on the Gibbs isospectral orbit"),
        Blocks(
            Paragraph(Text("For h > 0 put R = exp(2h/3), A = (R−1)²(R+1), and Z = (1+R³)². " +
                "The spectral roots are (1,R,R,R²), and the Gibbs density has eigenvalues " +
                "(1,R³,R³,R⁶)/Z. For a unitary frame U write H for relativeEntropy and " +
                "Δ for the ordinary-trace cubicEnergy minus sharpCoefficient(h) times H.")),
            Entry("entropy-moment", "relativeEntropy_eq_moment", "Orbital entropy identity",
                "The Gibbs-frame entropy identity gives H = 2h M/Z, where M = moment(R,U)."),
            Entry("deficit-normalization", "deficit_eq_normalizedCubicDeficit", "Exact deficit normalization",
                "The polynomial deficit D = deficit(R,U) equals 2 exp(h) Z times normalizedCubicDeficit. " +
                "The normalization in WuCubicBalancedRepeatedPairs then gives D = 2 exp(h) Z (4 cosh(h)/9) Δ."),
            Entry("sharp-entropy-square", "ordinaryTrace_ge_moment_sq", "Ordinary-trace entropy-squared bound",
                "For every unitary U the theorem bounds Δ below by " +
                "A(R²+R) M²/[2(R³−1)²(1+R³) · 2 exp(h) Z · (4 cosh(h)/9)]. " +
                "Substituting the entropy identity and 2 exp(h) cosh(h) = 1+R³ gives " +
                "Δ ≥ 9R(R+1)² H²/[32h²(R²+R+1)²]."),
            Entry("opposite-occupation", "ordinaryTrace_moment_sq_attained", "Opposite-occupation attainment",
                "The endpoint swap exchanging the empty and full occupations has positive M and attains " +
                "equality in the preceding moment-squared bound, hence also in the entropy-squared bound."),
            Entry("zero-deficit", "ordinaryTrace_eq_zero_iff", "Zero deficit characterizes Gibbs",
                "For every unitary U, Δ = 0 if and only if conjugating the Gibbs density by U fixes it."),
            Entry("rotation-order", "secondModeRotation_deficit_moment", "One-mode rotation",
                "For R > 1 the second-mode rotation through θ gives " +
                "D = A(1+R³)(R²+R) sin⁴(θ) and M = (R⁶−1) sin²(θ)."),
            Entry("rotation-entropy-square", "secondModeRotation_quadraticEntropy", "Quadratic entropy order",
                "At R = exp(2h/3), h > 0, the same rotation satisfies " +
                "[2h(R⁶−1)/Z]² D = A(1+R³)(R²+R) H². " +
                "Thus the ordinary-trace deficit has exactly quadratic entropy order along this orbit."))));

    private static DocumentBlock Entry(string id, string declaration, string title, string claim) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(claim))), DescribeRole.Theorem);
}
