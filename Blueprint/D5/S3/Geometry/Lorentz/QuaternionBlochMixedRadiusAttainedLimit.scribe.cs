using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class QuaternionBlochMixedRadiusAttainedLimitDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Lorentz/QuaternionBlochMixedRadiusAttainedLimit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attained mixed-radius secant maximum tends to an ambient derivative maximum.",
        H("The equal-radius limit of attained Bloch secant maxima"),
        Blocks(Describe.Lean(
            DescribeId.Create("aligned-mixed-radius-attained-left-limit"),
            DeclarationHandle.Create(Owner + ".aligned_mixed_radius_attained_left_limit"),
            H("The common sphere and ball derivative maximum"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix an aligned Bloch filter and an outer radius in (0,1]. Let the inner radius " +
                    "approach the outer radius from below. The attained mixed-radius secant maximum " +
                    "tends to the maximum operator norm of the ambient derivative on the outer sphere. " +
                    "The same value is the maximum on the closed ball.")),
                Paragraph(Text(
                    "The upper bound follows from the derivative estimate on the ball. For the lower " +
                    "bound, tilt a near-maximizing derivative direction strictly inward so that the " +
                    "short secants stay inside and reach the nearby inner spheres."))),
            DescribeRole.Theorem))));
}
