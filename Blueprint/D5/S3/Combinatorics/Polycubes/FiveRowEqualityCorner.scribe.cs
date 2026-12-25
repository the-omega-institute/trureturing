using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FiveRowEqualityCornerDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FiveRowEqualityCorner";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fractional coordinates at the sharp five-row threshold",
        H("Fractional coordinates at the sharp five-row threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("necessary-fraction-pattern"),
                DeclarationHandle.Create(Module + ".necessary_fraction_pattern"),
                H("Failure to beat the sharp threshold forces the exceptional oriented pattern"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a signed score box with integer endpoints and integer row offsets, at most five rows, and an extreme score point. A common positive denominator for the point is twice an integer at most three. Suppose every integer point in the box has a row with score at most the extreme score minus seven sixths.")),
                    Paragraph(Text("Exactly four coordinates are fractional. Orient each from its nearest integer toward the fractional point. Up to a permutation, their distances are one sixth, one third, one third, and one third. There are five rows, with signs --++, -+-+, -++-, +---, and ++++ in that coordinate order.")),
                    Paragraph(Text("With at most three fractional coordinates, nearest rounding or a corner distinct from every row's opposite corner gives a strictly better threshold. With four fractional coordinates, all rows are tight. Their scaled signed fractional parts have a common residue. The finite cover test leaves only the exceptional residue, and an isolating corner forces each of its five rows to occur."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowSharpRounding")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowEvenRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowVertex"))
        ]));
}
