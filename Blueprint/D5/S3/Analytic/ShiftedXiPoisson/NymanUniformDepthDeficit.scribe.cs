using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanUniformDepthDeficitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized depth remainder approaches its leading comparison value with a uniform finite-order bound.",
        H("Uniform deficit of the depth remainder"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-remainder-uniform-deficit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanUniformDepthDeficit.normalizedRemainder_uniform_deficit"),
                H("Finite-order deficit for a repeated maximal rate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix b > 0, a natural number d and a finite list T of rates in [0, b). "
                        + "Let D be any permutation of d + 1 copies of b followed by T. "
                        + "Put H equal to the product of 1/(1 − t/b) over T. At any natural order n "
                        + "and spectral argument s ≥ 0, multiply the positive remainder on D by "
                        + "1 + bs and divide by bⁿ times the binomial coefficient (n + d choose d). "
                        + "The deficit of this value from H is nonnegative and at most C/(n + 1) "
                        + "for one C ≥ 0 depending only on b, d and T.")),
                    Paragraph(Text(
                        "Normalize the largest rate to one. With a single unit rate, the weighted "
                        + "remainder is the sum of the zero-spectral tail coefficients below the "
                        + "current order plus the coefficient at that order evaluated at s. "
                        + "The omitted zero-spectral series bounds the deficit. Scaling the tail "
                        + "by a rate between all its entries and one gives a geometric bound "
                        + "uniform in the spectral argument.")),
                    Paragraph(Text(
                        "Adding another unit rate sums earlier deficits after multiplying them by "
                        + "their binomial weights. An order-zero correction adds at most one. "
                        + "The geometric bound first gives a uniform sum for the two-unit case. "
                        + "Each further addition is controlled by the finite sum of binomial weights. "
                        + "The final normalizing binomial coefficient supplies the factor 1/(n + 1). "
                        + "The existing normalized comparison supplies the sign."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth"))
        ]));
}
