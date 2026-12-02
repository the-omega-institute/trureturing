using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Lattices;

internal sealed class LatticeTriangleCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Barycentric coordinates identify a lattice triangle’s interior and boundary, whose lattice point counts satisfy the triangular Pick identity.",
        H("Lattice point counts of a triangle"),
        Blocks(
            Describe.Lean(DescribeId.Create("lattice-triangle-count-and-geometry"),
                DeclarationHandle.Create("D5/S3/Arith/Lattices/LatticeTriangleCount.count_and_geometry"),
                H("Euclidean lattice sets and counting identities"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/sakunkoosakunkoopaquin2026collinear")),
                Blocks(
                    Paragraph(Text("Take three integer vertices with nonzero difference determinant. "
                        + "The lattice sets described by strict and boundary barycentric inequalities "
                        + "are the preimages of the real convex hull’s interior and frontier. "
                        + "Both sets are finite.")),
                    Paragraph(Text("The absolute difference determinant plus two equals twice the interior "
                        + "count plus the frontier count. A unimodular change of basis sends one edge "
                        + "to a horizontal edge. Counting each half-open row gives the parallelogram "
                        + "count. Reflection pairs the two open triangles, leaving the frontier "
                        + "points of the original triangle with the two non-origin vertices omitted.")),
                    Paragraph(Text("The frontier count is the sum of the three gcd edge contents. "
                        + "The half-open edges partition the frontier lattice points, and Bézout’s "
                        + "identity counts each edge using its primitive lattice direction."))),
                DescribeRole.Theorem))));
}
