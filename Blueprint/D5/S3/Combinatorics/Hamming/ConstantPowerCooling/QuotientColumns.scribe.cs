using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class QuotientColumnsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Column parameters from the intersections of quotient rows.",
        H("Two incidence counts"),
        Blocks(
            Describe.Lean(DescribeId.Create("row-moments"),
                DeclarationHandle.Create(Prefix + "row_moments"),
                H("Column degree moments of a row subfamily"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the degrees by counting incidences. Their squares count ordered row intersections, including the eleven diagonal incidences for each row."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quotient-columns"),
                DeclarationHandle.Create(Prefix + "quotient_columns"),
                H("Every pair of columns meets twice"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Across all 56 rows the degrees sum to 616 and their squares sum to 6776. Equality in the mean square bound gives degree eleven. Restrict to the eleven rows through a point and remove that point. The remaining 55 degrees sum to 110 and their squares to 220, forcing every degree to be two."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient"))]));
}
