using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.TwirledThreshold;

internal sealed class CanonicalWeightMomentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The canonical Petz twirling density has unit mass, an explicit cosine transform, and second moment one third.",
        H("Canonical Petz twirling density and exact moments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("twirled-beta0-def"),
                DeclarationHandle.Create(Prefix + "beta0"),
                H("Canonical twirling density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real t, define beta0(t) = pi / (2 (cosh(pi t) + 1)). This density is a dilation by one half of the upper-strip Petz weight pi / (cosh(2 pi s) + 1)."))),
                DescribeRole.Definition),
            Entry("twirled-beta0-cosine-transform", "integral_beta0_mul_cos",
                "Exact Fourier cosine transform",
                "Changing variables s = t / 2 reduces the cosine transform of beta0 at frequency omega to the upper-strip Petz cosine transform at 2 omega, yielding 1 when omega = 0 and omega / sinh(omega) otherwise."),
            Entry("twirled-beta0-mass", "integral_beta0",
                "Unit normalization",
                "Evaluating the cosine transform at zero frequency gives integral beta0(t) dt = 1."),
            Entry("twirled-beta0-second-moment", "integral_sq_mul_beta0",
                "Exact second moment one third",
                "The difference quotients 2 (1 - cos(omega t)) / omega^2 converge pointwise to t^2 and are uniformly dominated by t^2. Dominated convergence with the cosine transform reduces the integral of t^2 beta0(t) to the zero-frequency limit of (2 / omega^2) (1 - omega / sinh(omega)), which equals 1 / 3."))));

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
