using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.PlanarTriangulation;

internal sealed class LawsonDocument : IScribeDocumentDefinition
{
    private const string Declaration = "D5/S3/Geometry/PlanarTriangulation/Lawson.exists_and_connected";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/lawson1972triangulations");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full planar triangulations exist and any two are connected by diagonal flips.",
        H("Planar triangulations and diagonal flips"),
        Blocks(
            Describe.Lean(DescribeId.Create("lawson-flip-connectivity"),
                DeclarationHandle.Create(Declaration), H("Lawson's theorem"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Consider a set of points in the real plane with Mathlib set cardinality at least three. This implies the set is finite. Assume every three distinct points are affinely independent. A full triangulation uses every vertex, covers the convex hull, and has the convex hull of the common vertices as the intersection of each pair of triangle hulls.")),
                    Paragraph(Text("A full triangulation exists. Any two full triangulations of the same point set can be joined by a finite sequence of full triangulations. At each move the two triangles along one diagonal of a convex quadrilateral are replaced by the two along the other diagonal.")),
                    Paragraph(Text("Choose generic lifting heights near the squared Euclidean norm. The small perturbation keeps all input vertices exposed, and the lower faces project to a full triangulation. Four lifted points are never coplanar, even when four projected points lie on a common circle.")),
                    Paragraph(Text("The affine planes of the triangles define a height function over the hull. If a face plane is too high at a vertex, a segment from inside that triangle to the vertex meets a downward bend. Exposure of the four vertices at the bend guarantees that the two diagonals properly cross. The flip strictly lowers the height exactly in the interior of the exchanged quadrilateral. On its boundary, the two interpolants use the same convex weights. The height agrees everywhere else. Finiteness and the uniqueness of the lower triangulation give a path from each triangulation to the same terminal mesh."))),
                DescribeRole.Theorem))));
}
