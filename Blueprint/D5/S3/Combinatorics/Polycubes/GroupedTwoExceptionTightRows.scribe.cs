using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class GroupedTwoExceptionTightRowsDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedTwoExceptionTightRows";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tight rows constrain all four membership pairs at a two-point score gap.",
        H("Tight rows with two exceptional groups"),
        Blocks(
            Describe.Lean(DescribeId.Create("tight-exception-rows"),
                DeclarationHandle.Create(Module + ".tight_exception_rows"),
                H("Each pair of exceptional bits occurs at a tight row"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take an even radius and a complete nonempty row order. Choose two distinct occupied membership patterns and require every other pattern to change at most twice between adjacent rows. For any feasible count vector at a real threshold at least two points above the exact grouped grid optimum, each of the four specified membership pairs occurs in a row whose score is exactly the threshold.")),
                    Paragraph(Text("The two exceptional counts are midpoints. For a specified pair, choose the nearest integer corner that lowers its rows by two points. The other pairs keep or increase their scores. If every row with that pair had strict slack, the minimum after rounding would be strictly above the threshold minus two. The integer optimizer on the fixed slice would then beat the grid optimum."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber"))
        ]));
}
