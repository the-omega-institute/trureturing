using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SphericalDevelopingHolonomyDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalDevelopingHolonomy";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SphericalGeometry/omegainstitute2026eightoctantsphericaldevelopment");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spherical transport in the eight-octant Klein bottle",
        H("Spherical transport in the eight-octant Klein bottle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("closed-signed-frames"),
                DeclarationHandle.Create(Owner + ".closed_frames_iff_even"),
                H("Closed walks and even signed axes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The closed walks in the stated edge gluing realize exactly the axis permutations with an even number of sign changes. Each selected walk has the indicated action on every input sign assignment."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tetrahedral-composition"),
                DeclarationHandle.Create(Owner + ".tetrahedralEquiv_compose"),
                H("The action on tetrahedral vertices preserves composition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The faithful action on the four even-sign vertices identifies the frame maps with the tetrahedral permutations and carries composition to composition."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("number-of-return-frames"),
                DeclarationHandle.Create(Owner + ".card_evenFrame"),
                H("There are twenty-four return frames"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The four tetrahedral vertices yield exactly twenty-four permutations and thus twenty-four return frames."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("local-frame-order"),
                DeclarationHandle.Create(Owner + ".base_link_order_two"),
                H("The developing action of each meridian has order two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("One circuit of the six-face link changes the frame for any initial sign assignment. Two consecutive circuits restore it."))),
                DescribeRole.Theorem))));
}
