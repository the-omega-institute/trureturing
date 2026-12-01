using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Analytic;

internal sealed class NymanCompletionFactorErrorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mellin error from the Nyman completion factor",
        H("Uniform Mellin error from the Nyman completion factor"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("uniform-completion-factor-mellin-error"),
                DeclarationHandle.Create(
                    "D5/S3/Weil/Analytic/NymanCompletionFactorError.uniform_completion_factor_mellin_error"),
                H("Uniform linear bound over the continuous weights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Weil/nist2026gammabinet")),
                Blocks(
                    Paragraph(Text(
                        "Write s₀ = 1/2 + it, s₋ = s₀ − (1 − k)ε and "
                        + "s₊ = s₀ + (1 + k)ε. Let A(s) = s(s − 1)Γℝ(s)/2 and "
                        + "Qε,k(t) = A(s₊)s₀/(A(s₋)s₋). There is one K > 0 such that "
                        + "for every ε in [0, 1/8] and every k in [0, 1], "
                        + "the function (Qε,k − 1)/s₀ belongs to L²(dt/(2π)) "
                        + "and has norm at most Kε.")),
                    Paragraph(Text(
                        "The right-half-plane digamma bound controls the complex derivative "
                        + "of the completion factor divided by its value. Along the horizontal "
                        + "segment, the Grönwall estimate applies to the normalized complex "
                        + "ratio minus one. The rational factor s₀/s₋ has deviation bounded by "
                        + "4ε. After division by s₀, both contributions are bounded by a constant "
                        + "times ε(2 + |t|)^(-3/4). Squaring and integrating gives the uniform bound.")),
                    Paragraph(Text(
                        "This estimates the completion correction used in Appendix M of "
                        + "Quantum Geometry. It applies independently of zeta zero locations. "
                        + "The first-order expansion of the shifted xi energy involves an "
                        + "additional limit over the zero product."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/Mertens/Cryptids/DigammaBinet/Foundation"))
        ]));
}

