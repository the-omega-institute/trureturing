using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;
internal sealed class StirlingUnboundedSpanArcSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "StirlingUnboundedSpanArcSupport", H("Actual Stirling arc supports and growing signed mass"), Blocks(
            Paragraph(Text("The two exact displayed paths are distinguished by their actual prefix count vector until layer four-m, then share their count/occupied state and every subsequent arc. The two disjoint signed supports of their literal layer-indexed arc-record indicators each have exactly four-m entries.")),
            Describe.Lean(DescribeId.Create("late-state-eq"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanArcSupport.late_state_eq"),
                H("Exact merged prefix state and common tail"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact merged prefix state and common tail for the actual preference counts, parking occupancy, and readout."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("early-arc-ne"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanArcSupport.early_arc_ne"),
                H("Distinct actual early arc records"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Distinct actual early arc records for the actual preference counts, parking occupancy, and readout."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("late-arc-eq"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanArcSupport.late_arc_eq"),
                H("Identical actual late arc records"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Identical actual late arc records for the actual preference counts, parking occupancy, and readout."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("positive-arc-support"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanArcSupport.positive_arc_support"),
                H("Exact positive signed arc support"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact positive signed arc support for the actual preference counts, parking occupancy, and readout."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("negative-arc-support"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanArcSupport.negative_arc_support"),
                H("Exact negative signed arc support"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact negative signed arc support for the actual preference counts, parking occupancy, and readout."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("arc-support-mass"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanArcSupport.arc_support_mass"),
                H("Exact four-m cardinality of both signed supports"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact four-m cardinality of both signed supports for the actual preference counts, parking occupancy, and readout."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("early-state-ne"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingUnboundedSpanArcSupport.early_state_ne"),
                H("Distinct internal states before the merge"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Distinct internal states before the merge for the actual preference counts, parking occupancy, and readout."))), DescribeRole.Theorem)
        )));
}
