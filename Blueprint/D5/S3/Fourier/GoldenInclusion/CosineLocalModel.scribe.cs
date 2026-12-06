using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Fourier.GoldenInclusion;

internal sealed class CosineLocalModelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Fourier/GoldenInclusion/CosineLocalModel";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/przybylski2026golden");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A coercive directional seminorm and a quadratic Taylor bound give two windows for the golden cosine translation error.",
        H("A local model for the golden cosine translation defect"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cosine-directional-norm"),
                DeclarationHandle.Create(Module + ".cosineDirectionalNorm"),
                H("Directional seminorm of the phase function"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The seminorm D(h) is the supremum over the torus of the absolute directional derivative in the real displacement h. Proposition 6.8 gives the first-order norm in the second phase direction from the Fibonacci shifts. For arbitrary h, two selected phases give a positive lower bound proportional to the maximum norm of h."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cosine-defect-taylor-bound"),
                DeclarationHandle.Create(Module + ".cosineDefect_taylor_bound"),
                H("Uniform quadratic error for real phase lifts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real displacement h, the absolute difference between the torus displacement defect and D(h) is at most 96π²‖h‖² in the maximum norm. The pointwise Taylor bound is uniform over the two phases, so it passes to the suprema."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cosine-transverse-window-sandwich"),
                DeclarationHandle.Create(Module + ".cosine_transverse_window_sandwich"),
                H("Two return windows for real almost periods"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The transverse minimum κ = min over real s of D(s,φs+1) is positive and attained at some s₀. There are constants A,B,ε₀ > 0. For 0 < ε < ε₀ and integer n, put δ = φn − round(φn). If |δ| ≤ ε/κ − Bε², the shift τ = n+s₀δ has uniform translation error at most ε, |τ − n| ≤ Aε, and round τ = n.")),
                    Paragraph(Text(
                        "Every real shift τ with uniform error at most ε has |τ − n| ≤ Aε and |φn − round(φn)| ≤ ε/κ + Bε² for n = round τ. The periodic defect and directional seminorm satisfy the hypotheses of the general transverse window theorem."))),
                DescribeRole.Theorem))));
}
