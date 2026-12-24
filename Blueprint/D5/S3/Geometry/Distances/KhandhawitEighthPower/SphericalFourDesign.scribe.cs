using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Distances.KhandhawitEighthPower;

internal sealed class SphericalFourDesignDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Distances/KhandhawitEighthPower/SphericalFourDesign.";

    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/khandhawit2026constant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Khandhawit Conjecture 4.3 at p = 4 gives a count with multiplicity and a tight spherical four-design at equality.",
        H("Eighth-power distance rigidity and spherical four-designs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("khandhawit-eighth-power-spherical-four-design"),
                DeclarationHandle.Create(Prefix + "eighth_power_spherical_four_design"),
                H("The off-center bound and the equality design"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In dimension d at least two, suppose the sum of eighth powers of distances to a finite indexed family is constant on a sphere of positive radius and at least one point differs from its center. At least d(d+3)/2 indices are off center, with repeated points counted by their indices.")),
                    Paragraph(Text("If the total index count equals d(d+3)/2, the points have a common positive radius about the testing sphere's center. Each displacement is that radius times its unit direction. The directions are distinct and form a set with N elements. Their four unweighted zonal identities hold for every unit test direction, and their equal-weight average of every real coordinate polynomial of total degree at most four equals its normalized round integral on the unit sphere.")),
                    Paragraph(Text("Polynomial harmonic extraction gives the weighted zonal equations from constancy. The paired kernel and strict radial correction give the bound and common radius at equality. The resulting unweighted zonal equations match the normalized round moments, which determine all polynomial averages through degree four."))),
                DescribeRole.Theorem)),
        []));
}
