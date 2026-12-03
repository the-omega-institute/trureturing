using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanConfluentFirstDepthDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth";
    private const string FixedTail = "D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A confluent divided difference gives an exact sign test for an admissible singular first depth.",
        H("The singular first depth of a prescribed Nyman tail"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("confluent-nyman-first-depth"),
                DeclarationHandle.Create(Module + ".confluent_fixed_tail"),
                H("Classify odd grids with a fixed tail by the confluent coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences"),
                    LibraryNoteRef.Create("D5/L/Estimation/nist2010interpolation")),
                Blocks(
                    Paragraph(Text(
                        "Fix a depth a in (0, 1) and a finite set B of depths strictly above a "
                        + "and at most one. The full grid consists of B, a and a moving first "
                        + "depth t in (0, a). For odd grid size M, let D(t) be the degree-(M − 1) "
                        + "coefficient of the interpolant of the Nyman kernel H.")),
                    Paragraph(Text(
                        "Let Q(x) be the product of x − b over b in B. The two Lagrange terms "
                        + "attached to t and a combine into the secant quotient of H divided by Q. "
                        + "As t increases to a, their sum tends to the derivative of H divided "
                        + "by Q at a. Each remaining term tends to H(b) divided by the square "
                        + "of b − a times the product of b − z over the other nodes z in B. "
                        + "Their sum with the derivative gives the finite limit L. The derivative "
                        + "is evaluated only at a, so a simple fixed node may equal one.")),
                    Paragraph(Text(
                        "The coefficient is positive sufficiently near zero because its moving "
                        + "Lagrange term has a positive second-order pole. The fixed-tail secant "
                        + "bound extends to the limit and gives D(t) ≥ L + 2(a − t) for t in (0, a). "
                        + "Continuity and strict decrease give exactly one zero when L is negative. "
                        + "When L is nonnegative, every admissible first depth has positive "
                        + "coefficient. The repeated node defines the limit of the coefficient, "
                        + "while sampling and the zero count use distinct depths."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(FixedTail))]));
}
