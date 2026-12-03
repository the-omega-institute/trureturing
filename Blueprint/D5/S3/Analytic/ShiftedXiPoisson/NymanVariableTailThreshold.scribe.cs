using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanVariableTailThresholdDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanVariableTailThreshold";
    private const string Confluent = "D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The confluent coefficient determines the singularity region for all three-node tails.",
        H("Fixed tails for three positive Nyman sampling depths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("variable-nyman-tail-threshold"),
                DeclarationHandle.Create(Module + ".fixed_last_depth_classification"),
                H("Classify three-node grids with a prescribed last depth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences"),
                    LibraryNoteRef.Create("D5/L/Estimation/nist2010interpolation")),
                Blocks(
                    Paragraph(Text(
                        "For ordered depths 0 < t < a < b ≤ 1, let D be the quadratic "
                        + "coefficient of the interpolant of the Nyman kernel. Put "
                        + "y = (1 − sqrt(1 − a))/2 and z = (1 − sqrt(1 − b))/2. There is "
                        + "exactly one singular first depth if and only if y exceeds "
                        + "(1 − 4z + sqrt(1 + 8z))/4. At and below that cutoff, D is "
                        + "strictly positive throughout the admissible first-depth interval.")),
                    Paragraph(Text(
                        "With p = sqrt(1 − a) and q = sqrt(1 − b), the confluent "
                        + "coefficient is the derivative of H(x)/(x − b) at a plus "
                        + "H(b) divided by the square of b − a. The kernel identity "
                        + "H(a) = 1/(1 − p) squared and the quotient derivative give the "
                        + "numerator −1 + 3p + 2q − (p + q) squared over the positive "
                        + "denominator p(1 − p) cubed times (1 − q) squared times "
                        + "(p + q) squared. The numerator is twice the quadratic "
                        + "y + 2z − 2(y + z) squared. The smaller root lies below the "
                        + "permitted y interval and the larger root gives the cutoff.")),
                    Paragraph(Text(
                        "Admissible middle depths have 0 < y < z. The larger root lies "
                        + "below z exactly when the quadratic evaluated at z is negative. "
                        + "That value is z(3 − 8z), so this happens for z > 3/8, or "
                        + "b > 15/16. A y strictly between the cutoff and z corresponds "
                        + "to the actual depth a = 4y(1 − y). Equality in the last-depth "
                        + "bound leaves no admissible singular grid."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Confluent))]));
}
