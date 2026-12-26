using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class SignedBoxHeightScanDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "SignedBoxHeightScan";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Clipped lines in a box support exact height updates along signed directions.",
        H("Signed Line Scans in a Rectangular Box"),
        Blocks(Describe.Lean(
            DescribeId.Create("height-table-spec"),
            DeclarationHandle.Create(Module + ".height_table_spec"),
            H("The signed line scan preserves every reachable height threshold"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Each group takes an integer multiplicity from zero through its capacity. It adds "
                    + "this multiplicity to the height and moves each box coordinate by that multiplicity "
                    + "with sign minus one, zero or one. The initial cell has room in both directions "
                    + "for the sum of the respective capacities.")),
                Paragraph(Text(
                    "Reflect coordinates with negative sign in their own intervals. Each resulting line "
                    + "starts when its smallest active coordinate is zero and ends at its first upper "
                    + "face. The predecessor of a cell at position p goes back by at most the smaller "
                    + "of p and the group capacity. The weighted line window computes the maximum "
                    + "reachable updated height over these predecessors. A zero direction raises the "
                    + "height by the group capacity at each reachable cell.")),
                Paragraph(Text(
                    "The partition counts every cell once across the lines. The positional count "
                    + "includes initialization, one final read, four window passes, and the directory "
                    + "and output passes for each nonzero group. Coordinate work, index construction, "
                    + "candidate scoring and reduction, and arithmetic bit costs are separate."))),
            DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Directory + "CompactGroupedFillTick"))]));
}
