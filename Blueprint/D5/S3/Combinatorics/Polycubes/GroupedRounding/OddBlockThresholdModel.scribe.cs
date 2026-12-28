using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class OddBlockThresholdModelDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedRounding/OddBlockThresholdModel";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five weighted rows with one odd block give explicit real and grid score laws.",
        H("A weighted cover with one odd block"),
        Blocks(
            Describe.Lean(DescribeId.Create("odd-block-weighted-cover"),
                DeclarationHandle.Create(Module + ".weighted_cover_exists"),
                H("A natural-threshold cover with exact scores"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a nonnegative integer a, put m = 2a+1. Take five weights m times (5,4,12,12,9), and m unit weights. The quota is 29m and the total weight is 43m. The complete five-row listing generates exactly the winning sets by upward closure.")),
                    Paragraph(Text("One occupied membership pattern changes exactly three times and every other pattern changes at most twice. No occupied pattern belongs to all five rows. The repeated block has one shared membership pattern.")),
                    Paragraph(Text("Write the radius as 2h+1. For h at most a, the real and grid optima both equal 4h-2a. For h greater than a, the real optimum is 3h+1-a. The grid optimum is below it by two when h-a is odd and by one when h-a is even. Explicit labels attain these scores and the row inequalities give the matching bounds."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction"))
        ]));
}
