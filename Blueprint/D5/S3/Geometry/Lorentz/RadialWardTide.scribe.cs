using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class RadialWardTideDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/Lorentz/RadialWardTide";
    private const string Digest = "Radial Ward tide kernels have sharp exterior endpoint enclosures.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Sharp radial Ward tide kernel enclosures"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("radial-ward-tide-enclosure"),
                DeclarationHandle.Create(Gid + ".radial_ward_tide_enclosure"),
                H("The incoming sign changes at twice the radius"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For positive observer radius and positive separation along the null "
                        + "coordinates, the early tide uses the negative of a positive magnitude. "
                        + "The late kernel factors into a strictly positive rational function "
                        + "times twice the radius minus the separation. Its sign and unique "
                        + "zero follow for every positive separation.")),
                    Paragraph(Text(
                        "The early magnitude strictly decreases at every positive separation. "
                        + "The late kernel strictly decreases through its zero from the left. "
                        + "For finite or nonnegative integrable weights, the interval endpoints "
                        + "bound the weighted response. Each bound is attained exactly when "
                        + "positive-weight separations concentrate at the corresponding endpoint, "
                        + "almost everywhere in the integral form.")),
                    Paragraph(Text(
                        "A positive observer radius keeps the rational denominators nonzero "
                        + "and the sign boundary in the positive-separation domain. The interval "
                        + "for late enclosures ends no later than that boundary."))),
                DescribeRole.Theorem))));
}
