using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;

internal sealed class IntervalParkingRunDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A vacancy separates the two sides of the parking run.",
        H("Parking at a vacant boundary"),
        Blocks(
            Describe.Lean(DescribeId.Create("parking-vacancy-split"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Parking/IntervalParkingRun.split_run"),
                H("The two sides park independently"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If one space stays vacant during the run, earlier cars "
                    + "on either side park as if only their side were present. A car that starts "
                    + "to the left cannot pass the vacancy. A car that starts to the right "
                    + "never moves left. Filtering retains each side's original arrival order."))),
                DescribeRole.Theorem)), []));
}
