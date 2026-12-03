using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanOddLastDepthDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanOddLastDepth";
    private const string Confluent = "D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth";
    private const string FixedTail = "D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient";
    private const string Kernel = "D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples";
    private const string Mean = "D5/S3/Analytic/Interpolation/UniformCoefficientBudget";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An even derivative determines whether a prescribed interior last depth admits a singular grid.",
        H("The interior last-depth criterion for odd Nyman grids"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("odd-nyman-interior-last-depth"),
                DeclarationHandle.Create(Module + ".singular_grid_ending_at_iff"),
                H("Classify singular odd grids ending at a prescribed interior depth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences"),
                    LibraryNoteRef.Create("D5/L/Estimation/nist2010interpolation")),
                Blocks(
                    Paragraph(Text(
                        "Let n be positive and even, and let b lie in (0, 1). "
                        + "For a grid of n+1 distinct positive depths with largest depth b, "
                        + "take the coefficient of degree n in the Lagrange polynomial "
                        + "interpolating the Nyman kernel at those depths. Some such grid "
                        + "has coefficient zero exactly when the order-n derivative "
                        + "of the kernel at b is strictly negative. "
                        + "If the derivative is nonnegative then every admissible grid "
                        + "has strictly positive coefficient of degree n.")),
                    Paragraph(Text(
                        "The order-(n+1) derivative is negative on (0, 1), so the "
                        + "order-n derivative is strictly decreasing there. The "
                        + "interpolation coefficient mean-value theorem supplies a "
                        + "nonnegative coefficient whenever that derivative is nonnegative "
                        + "at b. For strict positivity, move the first depth a small "
                        + "distance to the right while keeping it below the second "
                        + "depth. The new coefficient is nonnegative, and the fixed-tail "
                        + "secant bound makes the original coefficient strictly larger.")),
                    Paragraph(Text(
                        "If the order-n derivative is negative at b, continuity supplies "
                        + "an interval of negative derivative ending there. An equally "
                        + "spaced grid in the interval has negative coefficient by the "
                        + "mean-value theorem. Fix its tail. The confluent criterion "
                        + "would give positivity at every first depth if its limit were "
                        + "nonnegative. The negative grid therefore forces a negative "
                        + "limit and yields a singular grid with the same last depth b."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Confluent)),
         DocumentEdge.Dependency.Create(GidRef.Create(FixedTail)),
         DocumentEdge.Dependency.Create(GidRef.Create(Kernel)),
         DocumentEdge.Dependency.Create(GidRef.Create(Mean))]));
}
