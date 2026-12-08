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
                        "Fix a positive depth parameter a and nonnegative integers m and N. The depth "
                        + "rate list is two copies of 1 followed by m copies of 1/a. Let b be its maximum "
                        + "with multiplicity d+1, and put v=1/b. At positive cutoff k the first two "
                        + "squared gap rates are v exp(α/k) and v exp(β/k) for fixed real α and β. "
                        + "The N remaining squared gap rates are fixed squares qᵢ² strictly below v. "
                        + "The mass at index n=N+1 divided by k^(d+1) tends to the fixed-tie constant "
                        + "times the integral from zero to one of exp(xα+(1−x)β).")),
                    Paragraph(Text(
                        "The fixed-tie constant is a^(−m) b^(N+2)/(sqrt(b) d!) times the product "
                        + "of 1/(1−r/b) over the depth rates r strictly below b, and times the product "
                        + "of 1/(1−qᵢ²/v) over all N fixed gap rates. Both products count multiplicity, "
                        + "and an empty product is one.")),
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
