using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointContactMeanDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointContactMean";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A shared time mean characterizes attainment of the two-moment affine bound.",
        H("Time means on the two contact levels"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-attainer-iff-common-mean"),
            DeclarationHandle.Create(Gid + ".exists_attainer_iff_common_mean"),
            H("Attainment and matching probability densities"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix a positive budget and an affine fit with positive residual "
                    + "tolerance d. A signed density reaches the bound with both moments "
                    + "zero exactly when the residual levels d and minus d carry "
                    + "nonnegative unit densities with the same finite first moment.")),
                Paragraph(Text(
                    "The positive and negative parts of an attaining density each "
                    + "use half the budget. Normalizing them preserves equality of "
                    + "their time means. Conversely, scaling the difference of two "
                    + "unit densities with the same mean by half the budget realizes "
                    + "both cancellations and reaches the affine bound."))),
            DescribeRole.Theorem))));
}
