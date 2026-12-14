using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class OddNineDegreeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree.";

    private static readonly LibraryNoteRef Shah = LibraryNoteRef.Create("D5/L/EdgeLabeling/shah2026hexagonpendant");
    private static readonly LibraryNoteRef LowKapbasov =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/lowkapbasov2026evencycles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary Ramsey number of an octagon with an odd number of pendant leaves.",
        H("An octagon with an odd number of pendant leaves"),
        Blocks(Describe.Lean(
            DescribeId.Create("shah-odd-octagon-high-degree"),
            DeclarationHandle.Create(Prefix + "copy_of_high_degree_odd_octagon"),
            H("Forcing above degree k + 6"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Let k be odd and at least nine. In a red-blue coloring on 2k + 7 vertices, " +
                "a vertex with at least k + 7 red neighbors forces an ordinary octagon with k leaves " +
                "in one color. Avoidance excludes both a red seven-vertex path within that neighborhood " +
                "and an alternating red path with four vertices in it. The resulting degree-sum bound " +
                "yields a vertex with enough blue neighbors inside the neighborhood for a blue octagon, " +
                "and enough blue neighbors in the entire host for the leaves.")),
                Paragraph(Text(
                    "At k = 9 and red degree 16, the internal red degree sum is at most 76 and the " +
                    "crossing count at most 50. Including the 16 edges to the original vertex gives " +
                    "a sum of at most 142, so the selected vertex has red degree at most eight."))),
            DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shah-odd-octagon-forces"),
                DeclarationHandle.Create(Prefix + "ordinaryForces_octagonPendant"),
                H("Forcing at order 2k + 7"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Shah),
                Blocks(Paragraph(Text(
                    "Choose a vertex of maximum degree over both colors and call its maximizing color red. " +
                    "Write d for its red degree and a for its blue degree. When d is below k + 7, the " +
                    "opposite neighborhood has at least k vertices. Its red five-vertex paths are excluded " +
                    "by the attachment argument. Distinct attachments close an octagon at the maximum-degree " +
                    "vertex. A single common attachment either exceeds the degree maximum or leaves a " +
                    "complete blue crossing large enough to give the target.")),
                    Paragraph(Text(
                        "If a = d, apply the attachment argument in both colors and sum the crossing " +
                        "counts. If d is between k + 4 and k + 6, the red degree lower bound on the " +
                        "opposite neighborhood contradicts the combined internal and crossing edge bounds. " +
                        "The high-degree argument covers d at least k + 7."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shah-odd-octagon-ramsey"),
                DeclarationHandle.Create(Prefix + "ramsey_octagonPendant"),
                H("Exact ordinary Ramsey number"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Shah, LowKapbasov), Blocks(Paragraph(Text(
                    "For every odd k at least nine, the least positive forcing order of the octagon " +
                    "with k leaves at one vertex is 2k + 7. At order 2k + 6, color two cliques of size " +
                    "k + 3 red and their crossing edges blue. A connected red copy would need k + 8 " +
                    "vertices on one side. In a blue copy, four cycle vertices and all k leaves must " +
                    "lie on the side opposite the root. Both requirements exceed the side size, and " +
                    "restrictions of the coloring give avoidance at all smaller orders."))),
                DescribeRole.Theorem))));
}
