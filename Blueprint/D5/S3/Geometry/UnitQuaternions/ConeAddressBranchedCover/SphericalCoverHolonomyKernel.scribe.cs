using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SphericalCoverHolonomyKernelDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalCoverHolonomyKernel";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/omegainstitute2026eightoctantsphericaldevelopment");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The kernel of spherical monodromy",
        H("The kernel of spherical monodromy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("regular-frame-cover-realizes-holonomy-kernel"),
                DeclarationHandle.Create(Owner + ".regular_frame_cover_realizes_holonomy_kernel"),
                H("The projected fundamental group is the monodromy kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Postcompose each developing frame by the same even signed permutation of the coordinate axes. "
                + "The translations preserve the edge identifications and project to the identity on the bottle. "
                + "On the reference fiber they carry the initial frame to every other frame. If a loop fixes the "
                + "initial frame, uniqueness of lifted paths implies that it fixes all its translations. A loop "
                + "is in the image of the pointed fundamental group of the frame cover exactly when its lift at "
                + "the initial frame closes. This identifies the image with the kernel of the full monodromy "
                + "action."))),
                DescribeRole.Theorem))));
}
