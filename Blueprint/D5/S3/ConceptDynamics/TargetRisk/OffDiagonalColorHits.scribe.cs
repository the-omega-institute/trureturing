using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.TargetRisk;

internal sealed class OffDiagonalColorHitsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Predict the second color of an ordered pair of distinct positions from a summary of its first color. With some realized color allowed second, the loss against the exact first color is either zero or the largest allowed second-color multiplicity.",
        H("Color prediction for ordered distinct pairs"),
        Blocks(
            Paragraph(Text("The legal pairs have their first and second colors in their respective allowed sets. Each pair counts equally. A decoder chooses a second color from the observed summary of the first color. The finite factorization optimum gives the sum of the best attainable counts over observed groups.")),
            DependsOn.Lean("D5/S3/ConceptDynamics/TargetRisk/MaximumFactorCompatibleSubdomain.maximum_factor_compatible_subdomain"),
            Describe.Lean(DescribeId.Create("off-diagonal-color-hits-fixed"),
                DeclarationHandle.Create(Owner + "hits_constant"), H("Fixed-guess count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an allowed second color, multiply its multiplicity by the number of first positions. When that color is also allowed first, subtract its multiplicity to exclude identical positions. A guess outside the allowed second colors hits no pair."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("off-diagonal-color-hits-summary"),
                DeclarationHandle.Create(Owner + "summary_optimum"), H("Exact optimum for a summary"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The optimum is the number of allowed first positions times the largest allowed second-color multiplicity. Subtract that multiplicity exactly when all maximizing colors are allowed first and they all have the same summary. The formula includes empty legal sets, provided some realized color is allowed second."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("off-diagonal-color-hits-loss"),
                DeclarationHandle.Create(Owner + "hit_loss"), H("Loss relative to the first color"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A summary loses one largest multiplicity precisely when there are at least two maximizing colors, they are all allowed first, and their summaries coincide. In all other cases the full first color and the summary have equal optimal hit counts. A constant summary models prediction without the first color."))),
                DescribeRole.Theorem)),
        []));
}
