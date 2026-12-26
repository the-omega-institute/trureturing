using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class TreeGroupedFillTickDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "TreeGroupedFillTick";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Differences along a tree preserve the least fill tick and make the table widths depend on pairs of rows.",
        H("Exact Fill Ticks from Tree-Edge Differences"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tree-rectangle-tick-spec"),
                DeclarationHandle.Create(Module + ".tree_rectangle_tick_spec"),
                H("A tree of row differences preserves the exact fill tick"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Enumerate every row of the nonempty cover and number the supplied rooted tree "
                        + "so that each parent precedes its child. Reconstruct the row scores by accumulating "
                        + "differences from the root. For fixed differences, raising the root score raises "
                        + "every row score by the same amount. The earliest-tick interpretation follows "
                        + "from the grouped evaluator under its wall-free rectangle, reachability, "
                        + "bilateral axis count and feasible inclusion cover hypotheses.")),
                    Paragraph(Text(
                        "Each edge between rows S and T has one plus the product of the integer part of "
                        + "half the radius and the size of their symmetric difference many possible table "
                        + "positions. Axes shared by both rows or omitted by both contribute zero. Each "
                        + "bounded choice of group multiplicities keeps all its partial differences in the box.")),
                    Paragraph(Text(
                        "A group can increase some edge coordinates and decrease others. Reflect each "
                        + "decreasing coordinate in its own interval. The reflected box partitions into "
                        + "lines, and the clipped weighted window on a line uses exactly its legal predecessors. "
                        + "A zero difference direction only raises the stored root height.")),
                    Paragraph(Text(
                        "One initialization, one final height read, and at most six passes per group "
                        + "give the bound in the theorem. The count includes the group directory and output "
                        + "passes. Tree selection, group construction, index generation, coordinate work, "
                        + "candidate collection and reduction, and arithmetic bit costs are separate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("path-rectangle"),
                DeclarationHandle.Create(Module + ".path_rectangle"),
                H("A path uses 48 cells where every star needs at least 60"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The rectangle has left margins all one, right margins (2, 2, 3, 3, 5), "
                    + "coarse distance nine and radius two. The path orders the four feasible cover rows "
                    + "013, 012, 23 and 4, with axes numbered from zero. Its evaluator returns 22."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "SignedBoxHeightScan")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "CompactGroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoverSearch"))
        ]));
}
