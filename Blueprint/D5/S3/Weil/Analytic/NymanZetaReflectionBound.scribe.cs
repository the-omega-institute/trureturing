using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Analytic;

internal sealed class NymanZetaReflectionBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform zeta reflection near the critical line",
        H("Uniform zeta reflection near the critical line"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("zeta-reflection-norm-le"),
                DeclarationHandle.Create(
                    "D5/S3/Weil/Analytic/NymanZetaReflectionBound.zeta_reflection_norm_le"),
                H("One reflection bound for all damping offsets through one quarter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Weil/baezduarte2002nyman")),
                Blocks(
                    Paragraph(Text(
                        "For every real height t and every real offset e between zero and one "
                        + "quarter, the norm of ζ at 1/2 − e + it is at most a uniform positive "
                        + "constant times (1 + |t|)^e times the norm of ζ at 1/2 + e + it.")),
                    Paragraph(Text(
                        "At height |t| at least one, the horizontal derivative of the log "
                        + "norm of the real Gamma factor is bounded above by "
                        + "half of log(1 + |t|) plus 10. The two real parts are separated by "
                        + "2e. The mean value bound, followed by exponentiation, bounds the "
                        + "Gamma norm ratio by exp(5) times (1 + |t|)^e.")),
                    Paragraph(Text(
                        "At height |t| at most one, the Gamma norm ratio is continuous on the "
                        + "compact parameter rectangle and its denominator is positive. "
                        + "The completed zeta functional equation and conjugation convert "
                        + "the Gamma bounds into the stated comparison. The product form "
                        + "also applies at common zeros.")),
                    Paragraph(Text(
                        "This extends the quotient bound in Báez-Duarte's Lemma 2.2, equation "
                        + "(2.2), on PDF page 3. That bound takes offsets at most a fixed "
                        + "number strictly below one quarter. The functional equation puts "
                        + "real part 1/4 − e/2 in the denominator's complex Gamma factor. "
                        + "The printed ratio repeats the numerator's plus sign there. "
                        + "The product inequality includes the endpoint and common zeros."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/Boundary/LogNormDirectionalDerivative"))
        ]));
}
