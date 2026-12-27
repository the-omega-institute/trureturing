using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class GroupedEvenExceptionalColumnDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedEvenExceptionalColumn";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At even radius one exceptional membership group preserves the floored tick.",
        H("Even-radius floor with one exceptional group"),
        Blocks(
            Paragraph(Text("The even radius makes all original offsets zero, so the offsets in the root orientation agree modulo four. Fix the exceptional group's normalized count to a nearest integer. Its coefficient in each row is two or negative two, hence each row loses at most one point. After fixing that count, the other columns are intervals and the height constraints have integer right-hand sides. The interval optimizer attains the optimum of that slice at integer counts. The actual grid maximum is thus at most one below the unrestricted real maximum. The tick base term and the grid score are even, so taking the floor after dividing the numerator by two gives the same tick.")),
            Describe.Lean(DescribeId.Create("grouped-even-tick-with-at-most-one-exception"),
                DeclarationHandle.Create(Module + ".grouped_even_tick_with_at_most_one_exception"),
                H("The exact even-radius tick with at most one exception"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take a complete nonempty list of cover rows, with at most one occupied membership pattern changing more than twice. At even natural radius r and natural distance D, the grouped real score has a greatest value s and the evaluator returns the natural conversion of the floor of (2(r+1)D−kr+s)/2. If the cover consists of feasible positive sets and covers every feasible positive set by inclusion, the rectangular tick theorem identifies the result with the least attainable tick for a reachable wall-free rectangle with D≥k and an attainable tick at width r+1."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ParityScoreRounding"))
        ]));
}
