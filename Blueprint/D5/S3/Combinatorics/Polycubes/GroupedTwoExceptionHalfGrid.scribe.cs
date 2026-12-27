using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class GroupedTwoExceptionHalfGridDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedTwoExceptionHalfGrid";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Half-grid certificates for a two-point score gap above the integer optimum.",
        H("Half-grid certificates with two exceptional groups"),
        Blocks(
            Paragraph(Text("The shared gap theorem gives a half-grid witness. At radius two the doubled group counts can be split among the axes of each group, with each axis taking a value of zero, one, or two.")),
            Describe.Lean(DescribeId.Create("half-grid-of-two-point-gap"),
                DeclarationHandle.Create(Module + ".half_grid_of_two_point_gap"),
                H("Half-integral counts attain the threshold at a two-point gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take a complete nonempty cover order at even radius. Choose two distinct occupied membership patterns and require every other pattern to change at most twice. If the grouped grid optimum is p and a real score threshold s is feasible with s at least p plus two, there are integer doubled counts within the doubled group capacities whose half-counts give a score of at least s on every row."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionGap"))
        ]));
}
