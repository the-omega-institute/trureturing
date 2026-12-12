using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class QuaternionBlochMixedRadiusDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Lorentz/QuaternionBlochMixedRadius";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An ordered normalized Bloch filter admits a meridian formula for its largest mixed-radius secant.",
        H("Attainment on distinct Bloch spheres"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("aligned-mixed-radius-secant"),
                DeclarationHandle.Create(Owner + ".aligned_mixed_radius_secant"),
                H("Attained secant maximum on a signed meridian"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix orthogonal unit vectors e and j, filter coefficients a and b in [0,1), " +
                        "and radii 0 ≤ B < A ≤ 1. Apply the two filters along e with b first and divide " +
                        "by the real output trace. The largest Euclidean secant ratio for one input " +
                        "on each sphere is attained by inputs in the plane spanned by e and j.")),
                    Paragraph(Text(
                        "For fixed axial coordinates, the two signed meridian endpoints give the " +
                        "extreme input chord lengths allowed by the transverse norms. The exact " +
                        "squared ratio is a term independent of relative azimuth plus a correction " +
                        "divided by the squared input chord. The sign of the correction selects " +
                        "the appropriate endpoint. The radius gap keeps this divisor positive. " +
                        "The reduced quotient reaches a maximum on the product of the two circles."))),
                DescribeRole.Theorem))));
}
