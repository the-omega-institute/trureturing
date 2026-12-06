using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Fourier.GoldenInclusion;

internal sealed class TransverseWindowDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Fourier/GoldenInclusion/TransverseWindow";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A coercive seminorm approximation bounds small sublevels by two integer return windows.",
        H("Transverse return windows for periodic defects"),
        Blocks(Describe.Lean(
            DescribeId.Create("transverse-window-sandwich"),
            DeclarationHandle.Create(Module + ".transverse_window_sandwich"),
            H("Inner and outer windows with quadratic error"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let α be real. Let Ψ be a continuous nonnegative defect on the real plane, invariant under integer translations in both coordinates and with zeros confined to the integer lattice. Let D be a seminorm bounded below by c‖·‖ for c > 0 and above by C‖·‖, using the maximum norm. Assume |Ψ(z) − D(z)| ≤ M‖z‖² for ‖z‖ ≤ r, with M ≥ 0 and r > 0.")),
                Paragraph(Text(
                    "There are an attained minimum κ = D(s₀,αs₀+1) > 0 of D(s,αs+1) over all real s and constants A,B,ε₀ > 0. For 0 < ε < ε₀, write δ = αn − round(αn) for an integer n.")),
                Paragraph(Text(
                    "If |δ| ≤ ε/κ − Bε², the real shift τ = n + s₀δ satisfies Ψ(τ,ατ) ≤ ε, |τ − n| ≤ Aε, and round τ = n. Conversely, each τ with Ψ(τ,ατ) ≤ ε has |τ − n| ≤ Aε and |αn − round(αn)| ≤ ε/κ + Bε² for n = round τ.")),
                Paragraph(Text(
                    "Compactness and coercivity locate the small sublevel near the lattice. Minimizing on the transverse line controls the leading width, and the quadratic estimate controls the width error in both directions."))),
            DescribeRole.Theorem))));
}
