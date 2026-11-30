using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Analytic;

internal sealed class NymanMellinL2Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mellin–Plancherel on the Nyman half-line",
        H("Mellin–Plancherel on the Nyman half-line"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mellin-critical-norm-sq"),
                DeclarationHandle.Create("D5/S3/Weil/Analytic/NymanMellinL2.mellin_critical_norm_sq"),
                H("Critical-line Mellin energy equals the half-line squared norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Weil/baezduarte2002nyman")),
                Blocks(
                    Paragraph(Text(
                        "Let f be a complex L2 function on the positive half-line with Lebesgue "
                        + "measure. Assume that its Mellin integral at 1/2 is absolutely convergent. "
                        + "The integral of the squared modulus of its Mellin transform at "
                        + "1/2 minus 2πiξ, over real Fourier frequencies ξ, equals the squared "
                        + "half-line L2 norm of f.")),
                    Paragraph(Text(
                        "Under x = exp(u), the factor exp(u/2) converts half-line Lebesgue L2 "
                        + "to additive Lebesgue L2. The exponential change of variables also "
                        + "preserves the almost-everywhere identification needed to define "
                        + "this isometry on L2 classes. The inverse sends a measurable representative "
                        + "g to x ↦ exp(−log(x)/2) g(log(x)) on the positive half-line.")),
                    Paragraph(Text(
                        "Absolute convergence at the real midpoint makes the logarithmic "
                        + "half-density integrable. Its ordinary Fourier integral agrees "
                        + "almost everywhere with its L2 Fourier transform by the whole-line Fourier "
                        + "agreement theorem. The Mellin substitution and "
                        + "Fourier Plancherel then give the stated identity.")),
                    Paragraph(Text(
                        "The identity transfers a critical-line error estimate to an error "
                        + "in the Nyman norm. For the natural-dilation convergence argument "
                        + "it requires a separate estimate on the Mellin transforms of the "
                        + "damped Möbius sums."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanTailCentering")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/ZetaGamma/FormCore/LineFourier")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/Dilation/MellinDilationFlow"))
        ]));
}
