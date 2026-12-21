using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Distances.KhandhawitEighthPower;

internal sealed class SphereRigidityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Distances/KhandhawitEighthPower/SphereRigidity.";

    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/khandhawit2026constant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "This is the eighth-power case of the point-count and equality conclusions of Khandhawit Conjecture 4.3 through the four unweighted zonal identities. The input may include repeated points and points at the center.",
        H("Original-sphere bound and equality"),
        Blocks(
            Paragraph(Text("The source problem is Khandhawit Conjecture 4.3 at p = 4.")),
            Describe.Lean(
                DescribeId.Create("khandhawit-eighth-power-sphere-rigidity"),
                DeclarationHandle.Create(Prefix + "eighth_power_sphere_rigidity"),
                H("eighth power sphere rigidity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For dimension at least two, a constant eighth-power distance sum on a sphere of positive radius with at least one off-center point forces at least d(d+3)/2 off-center indices. If the total index count equals that number, all points have common positive radius, their unit directions are injective, and all four unweighted zonal moments vanish for every unit test direction. These identities supply the directional data for the spherical-design conclusion."))),
                DescribeRole.Theorem)),
        []));
}
