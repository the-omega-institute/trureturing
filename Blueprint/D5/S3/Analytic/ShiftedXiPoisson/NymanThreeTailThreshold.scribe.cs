using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanThreeTailThresholdDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanThreeTailThreshold";
    private const string Confluent = "D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit confluent coefficient determines the sharp middle-depth threshold.",
        H("The three-node threshold at depth one"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-nyman-depth-threshold"),
                DeclarationHandle.Create(Module + ".singular_first_depth_iff"),
                H("Classify three-node grids ending at depth one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences"),
                    LibraryNoteRef.Create("D5/L/Estimation/nist2010interpolation")),
                Blocks(
                    Paragraph(Text(
                        "Fix an intermediate depth a in (0, 1). For each first depth t in (0, a), "
                        + "let D(t) be the coefficient of degree two of the interpolant of the "
                        + "Nyman kernel H at t, a and 1. Exactly one admissible t has D(t) = 0 "
                        + "if and only if a exceeds (3 sqrt(5) − 5)/2. Every admissible t has "
                        + "D(t) > 0 if and only if a is at or below this threshold.")),
                    Paragraph(Text(
                        "The confluent formula combines the two terms at t and a as t tends to a. "
                        + "The remaining depth is one, so the limit is the derivative of "
                        + "H(x)/(x − 1) at a plus H(1)/(1 − a) squared. With s = sqrt(1 − a), "
                        + "the kernel equals 1/(1 − s) squared. The quotient derivative gives "
                        + "the numerator 3s − 1 − s squared over the positive denominator "
                        + "s cubed times (1 − s) cubed.")),
                    Paragraph(Text(
                        "Writing c = (3 − sqrt(5))/2 factors the numerator into "
                        + "(s − c)(3 − s − c). The second factor is positive, so the limit "
                        + "is negative exactly when a > 1 − c squared. The fixed-tail criterion "
                        + "gives uniqueness on that side and strict positivity on the other, "
                        + "including equality. The calculation concerns three sampling depths "
                        + "with last depth one."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Confluent))]));
}
