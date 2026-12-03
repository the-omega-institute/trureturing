using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class HistogramDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/Histogram.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite histogram counts the accepted templates with two to four pairs.",
        H("The Finite Template Histogram"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-pairs"),
                DeclarationHandle.Create(Prefix + "row_two"), H("Two pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For zero through four long pairs the counts are 1, 8, 10, 0 and 0."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("three-pairs"),
                DeclarationHandle.Create(Prefix + "row_three"), H("Three pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For zero through four long pairs the counts are 4, 32, 56, 28 and 0."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-pairs"),
                DeclarationHandle.Create(Prefix + "row_four"), H("Four pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For zero through four long pairs the counts are 4, 24, 50, 44 and 14. Partition by the partner of slot zero to evaluate seven finite branches."))), DescribeRole.Theorem))));
}
