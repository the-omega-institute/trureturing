using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class GroupedFivePatternRoundingDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedFivePatternRounding";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With two exceptional columns, at most five occupied membership patterns preclude a two-point score gap for an inclusion antichain.",
        H("A five-pattern bound for even-radius rounding"),
        Blocks(
            Describe.Lean(DescribeId.Create("real-score-below-grid-plus-two"),
                DeclarationHandle.Create(Module + ".real_lt_grid_add_two_of_at_most_five_patterns"),
                H("Five occupied patterns suffice for the even-radius bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a finite inclusion antichain and a complete nonempty row order at even radius. Count occupied membership patterns by grouping axes with the same membership column. Suppose there are at most five such patterns. Mark two distinct occupied patterns and require at most two adjacent changes in every other pattern. If the grouped evaluator returns the grid optimum p, each feasible real score is strictly below p plus two.")),
                    Paragraph(Text("A two-point gap supplies a half-grid witness and a tight row for each of the four exceptional membership pairs. The two marked doubled counts are odd. The tight equalities and even threshold force four odd doubled counts. Zero-capacity positions fill out the five columns when fewer are occupied.")),
                    Paragraph(Text("The positive threshold forces the rows to intersect. Reduce each row's slack modulo four. The membership bits on the odd columns and the common residue determine the least possible slack. A finite check on the compatible tight rows finds a common choice of the four rounding directions that respects every compatible row. Halving the adjusted counts gives a point in the original integer box meeting the same threshold."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionTightRows"))
        ]));
}
