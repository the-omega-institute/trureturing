using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanTwoGapSplittingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapSplitting";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two moving squared gaps at the critical radius",
        H("Two moving squared gaps at the critical radius"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-gap-splitting-critical-limit"),
                DeclarationHandle.Create(Module + ".twoGapSplitting_critical_limit"),
                H("Critical remainder mass for two splitting gaps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix the positive depth a and the nonnegative integer m. Let b be the maximal depth "
                        + "rate with multiplicity d+1 and let v satisfy bv=1. At each positive "
                        + "cutoff k the two squared gaps are v exp(α/k) and v exp(β/k), with "
                        + "α and β arbitrary real numbers. The mass divided by k^(d+1) tends to "
                        + "the fixed-tie constant times the integral from zero to one of "
                        + "exp(xα+(1−x)β).")),
                    Paragraph(Text(
                        "The two-rate remainder is a first divided difference. With distinct "
                        + "splitting parameters, each resolvent term in its numerator has an "
                        + "error bounded uniformly in the spectral argument. After division "
                        + "by the rescaled rate difference, the resulting error is small "
                        + "relative to the fixed double-root remainder. Multiplication by the "
                        + "nonnegative depth kernel preserves the comparison under integration. "
                        + "Equal parameters use common dilation.")),
                    Paragraph(Text(
                        "The constant retains the maximal depth-rate multiplicity and the "
                        + "strictly smaller depth rates. The gap vector has exactly two "
                        + "coordinates."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanMovingRadius")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections"))
        ]));
}
