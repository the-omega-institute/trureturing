using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanThreeGapSplittingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three moving squared gaps at the critical radius",
        H("Three moving squared gaps at the critical radius"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-gap-splitting-fixed-tail-critical-limit"),
                DeclarationHandle.Create(Module + ".threeGapSplitting_fixedTail_critical_limit"),
                H("Critical mass with three splitting gaps and a fixed tail"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a positive depth parameter a. The depth rates are two copies of 1 and m copies of 1/a. "
                        + "Let b be their maximum, with multiplicity d+1, and set v=1/b. At positive cutoff k, "
                        + "the first three squared gap rates are v exp(α/k), v exp(β/k), and v exp(γ/k). "
                        + "The three exponents are fixed reals. The N remaining squared gap rates are fixed "
                        + "and strictly smaller than v.")),
                    Paragraph(Text(
                        "At gap index N+2 the mass divided by k^(d+2) tends to the fixed triple-tie constant "
                        + "times twice the integral of exp(xα+yβ+(1−x−y)γ) over x,y≥0 and x+y≤1. "
                        + "The fixed constant is a^(−m) b^(N+3)/(2 sqrt(b) d!) times the two products of "
                        + "1/(1−r/b) over the submaximal depth rates and 1/(1−qᵢ²/v) over the fixed gap rates. "
                        + "Both products count multiplicities.")),
                    Paragraph(Text(
                        "At zero spectral parameter, the recurrence gives the complete homogeneous sum over the triangular lattice. "
                        + "At nonnegative spectral parameter, the difference from the singleton resolvent times that sum "
                        + "is a boundary term bounded linearly in the order. A fixed shift of the order leaves the "
                        + "quadratic limit unchanged. A geometric convolution handles the fixed rates, and the "
                        + "normalized depth kernel gives an integrable bound for the mass.")),
                    Paragraph(Text(
                        "When all three exponents equal t, twice the integral equals exp(t). "
                        + "The fixed rates may be zero or repeated. "
                        + "A further rate at v falls outside the bound. The mass belongs to the stated finite-gap model."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapFixedTail")),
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
