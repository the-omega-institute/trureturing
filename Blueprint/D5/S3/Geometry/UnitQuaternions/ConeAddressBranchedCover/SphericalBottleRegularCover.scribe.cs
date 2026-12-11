using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SphericalBottleRegularCoverDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalBottleRegularCover";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The covering over the punctured Klein bottle",
        H("The covering over the punctured Klein bottle"),
        Blocks(Describe.Lean(
            DescribeId.Create("regular-bottle-cover"),
            DeclarationHandle.Create(Owner + ".spherical_development_bottle_regular_cover"),
            H("The projection to the punctured Klein bottle has twenty-four sheets"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The projection forgets the orthogonal frame on an octant. Any identification in the bottle can be lifted from the representative of a chosen framed point. At a face interior, its frame identifies the local sheet. Along an open edge, the two incident frames form one sheet and the projection is injective on their glued neighborhood. Both neighborhoods give open embeddings into the bottle. The fiber over each regular point consists of the twenty-four frame choices over an octant representative."))),
            DescribeRole.Theorem))));
}
