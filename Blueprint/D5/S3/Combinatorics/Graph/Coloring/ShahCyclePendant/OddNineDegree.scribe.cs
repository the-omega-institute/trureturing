using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class OddNineDegreeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "High-degree forcing for odd pendant counts of at least nine.",
        H("A high-degree vertex forces the pendant octagon"),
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
            DescribeRole.Theorem))));
}
