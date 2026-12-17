using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Projective;

internal sealed class SkewPlaneCoordinatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Projective/SkewPlaneCoordinates.";
    private static readonly LibraryNoteRef Coordinates =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/favacchiokettinger2026skewplanes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three complementary planes determine coordinates for the whole family.",
        H("Graph coordinates for skew planes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("graph-coordinates"),
                DeclarationHandle.Create(Prefix + "normalize_pairwise_complementary_planes"),
                H("Graph coordinates for a family of complementary subspaces"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Coordinates),
                Blocks(
                    Paragraph(DefinitionDsl.Text("Index the vector subspaces of a finite-dimensional complex space by an option type. Distinct indices give complementary subspaces. Choose two distinct ordinary indices for zero and identity and a finite coordinate index type whose cardinality equals the rank of the zero subspace. A complex linear equivalence of the ambient space with two copies of the coordinate space sends the distinguished subspace to the vertical subspace and sends every ordinary subspace to a matrix graph. The chosen ordinary graphs are zero and identity. Differences of matrices at distinct ordinary indices are invertible.")),
                    Paragraph(DefinitionDsl.Text("Use the zero and vertical subspaces as the ambient direct sum. Projection along the vertical subspace identifies each ordinary subspace with the first summand. The identity subspace provides the identification of the two summands. A vector in the kernel of a matrix difference belongs to both graphs, so the difference map is injective and hence invertible in finite dimension."))),
                DescribeRole.Theorem))));
}
