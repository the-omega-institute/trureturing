using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;
internal sealed class StirlingOccupiedRangeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "StirlingOccupiedRange", H("Exact occupied interval of Stirling parking"), Blocks(
            Describe.Lean(DescribeId.Create("stirling-spots-nodup"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingOccupiedRange.stirling_spots_nodup"),
                H("No repeated actual parking spot"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual least-vacant parking spots of every Stirling permutation are pairwise distinct."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stirling-spots-mem-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingOccupiedRange.stirling_spots_mem_iff"),
                H("Exact positive occupied interval"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every Stirling permutation of order m, a natural spot occurs in the actual parking output exactly when it is positive and at most twice m, including the empty case m equal to zero."))), DescribeRole.Theorem)
        )));
}
