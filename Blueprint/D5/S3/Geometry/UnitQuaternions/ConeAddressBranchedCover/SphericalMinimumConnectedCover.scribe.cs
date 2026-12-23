using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SphericalMinimumConnectedCoverDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalMinimumConnectedCover";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/omegainstitute2026eightoctantsphericaldevelopment");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimal single-valued spherical development",
        H("The minimal single-valued spherical development"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("single-valued-spherical-cover-minimal"),
                DeclarationHandle.Create(Owner + ".single_valued_spherical_cover_minimal"),
                H("Every single-valued cover factors through the frame cover"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Give the competing cover a developing value compatible with continuing the initial frame "
                + "along paths. The base charts give local path connectedness, so a connected competing cover is "
                + "path connected. The constant path identifies the initial value. Choose the comparison point "
                + "inside one face with positive, pairwise distinct "
                + "coordinates. The absolute developed coordinates identify the permutation and their signs "
                + "identify the frame. Every loop of the competing surface therefore fixes the initial lifted "
                + "frame. The covering lifting criterion gives a unique pointed continuous factor, which "
                + "preserves the development by uniqueness of path lifts. By lifting the projection of a path to "
                + "any frame point through the competing cover, every frame point is in the image. In particular "
                + "the finite fiber of the competing cover has at least twenty-four points."))),
                DescribeRole.Theorem))));
}
