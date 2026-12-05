using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanTwoGapFixedTailDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapFixedTail";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two moving squared gaps and a fixed subcritical tail",
        H("Two moving squared gaps and a fixed subcritical tail"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-gap-splitting-fixed-tail-critical-limit"),
                DeclarationHandle.Create(Module + ".twoGapSplitting_fixedTail_critical_limit"),
                H("Critical mass with two splitting gaps and a fixed tail"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let b be the maximal depth rate with multiplicity d+1, and let bv=1. "
                        + "At cutoff k the first two squared gap rates are v exp(α/k) and v exp(β/k). "
                        + "The remaining finitely many squared gap rates are fixed and strictly below v. "
                        + "After division by k^(d+1), the mass tends to the fixed-tie constant for the "
                        + "same tail times the integral from zero to one of exp(xα+(1−x)β).")),
                    Paragraph(Text(
                        "For each fixed shift of the cutoff order, the normalized two-gap remainder "
                        + "has the same limit. Its terms admit a common bound for all orders at most k. "
                        + "After rates are divided by v, a fixed tail rate r contributes a convolution "
                        + "weighted by powers of r. Dominated convergence sums these weights to 1/(1−r). "
                        + "The normalized depth kernel then gives an integrable bound for the mass.")),
                    Paragraph(Text(
                        "The formula allows equal splitting exponents and zero or repeated tail rates. "
                        + "The inequality on each fixed tail rate is strict. Another tied rate changes "
                        + "the normalization in the fixed-gap case."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapSplitting")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections"))
        ]));
}
