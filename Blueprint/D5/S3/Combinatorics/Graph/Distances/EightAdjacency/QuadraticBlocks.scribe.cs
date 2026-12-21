using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.EightAdjacency;

internal sealed class QuadraticBlocksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/EightAdjacency/QuadraticBlocks.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic transversal blocks.",
        H("Quadratic transversal blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quadratic-transversal-blocks"),
                DeclarationHandle.Create(Owner + "exists_quadratic_blocks"),
                H("Unique interpolation in three groups"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Assume a family of six-element group blocks contains every group and contains every group triple "
                    + "in exactly one member. Take a modulus coprime to 30 and label the points in each group by its residues. "
                    + "The lifted blocks are indexed by a group block and three coefficients over the residue ring. "
                    + "Each block has six points, with at most one point in any group. Every point lies in a block, and every "
                    + "three-point subset using distinct groups lies in exactly one block. Distinct blocks meet in at most two points. "
                    + "To interpolate, order the six groups of the master block and use their positions as evaluation arguments. "
                    + "Each difference between distinct positions is a unit, so the three-row Vandermonde matrix is invertible."))),
                DescribeRole.Theorem)),
        []));
}
