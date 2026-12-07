using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanApproachingTailDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanApproachingTail";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A moving subcritical tail in the three-gap critical limit",
        H("A moving subcritical tail in the three-gap critical limit"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-gap-approaching-tail-critical-limit"),
                DeclarationHandle.Create(Module + ".threeGapSplitting_approachingTail_critical_limit"),
                H("Critical mass with three splitting gaps and a moving tail rate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a positive depth parameter a. Let b be the largest depth rate, with multiplicity d+1, "
                        + "and set v=1/b. At cutoff k, take squared gap rates v exp(α/k), v exp(β/k), v exp(γ/k), "
                        + "and v r_k, followed by N fixed squared rates strictly less than v. "
                        + "The three exponents are fixed real numbers. Require 0 ≤ r_k < 1 and k(1−r_k) tending to infinity.")),
                    Paragraph(Text(
                        "The mass at gap index N+3 multiplied by 1−r_k and divided by k^(d+2) tends to "
                        + "b times the fixed triple-tie constant for the original N+3 gaps, times the average "
                        + "of exp(xα+yβ+(1−x−y)γ) on the coordinate triangle. "
                        + "This average uses twice Lebesgue measure on the triangle.")),
                    Paragraph(Text(
                        "For the three splitting rates and fixed tail, at every nonnegative spectral argument "
                        + "and order i<k, the remainder increment from i to i+1 is at most a constant times k+1 "
                        + "in absolute value. After division by (k+1)^2, shifting from k to k−j for 0≤j≤k has "
                        + "an error at most a constant times j/(k+1). The geometric first moment controls these "
                        + "errors. The terminal mass is at most 1/[k(1−r_k)] for positive k. "
                        + "The same depth kernel supplies an integrable bound and the additional gap contributes a factor b.")),
                    Paragraph(Text(
                        "The result allows repeated or zero fixed rates and coincident exponents. "
                        + "It applies to a nonconvergent sequence of tail rates when the stated divergence still holds. "
                        + "Bounded k(1−r_k) is a separate scaling regime."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapFixedTail")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing"))
        ]));
}
