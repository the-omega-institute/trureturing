using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;
internal sealed class StirlingPrefixSaturationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "StirlingPrefixSaturation", H("Exact occupied-prefix saturation for Stirling parking"), Blocks(
            Paragraph(Text("A prefix of n+1 positive bounded preferences with displacement at most one fills exactly the interval 1 through n+1. The remaining spots and preferences are forced by the literal parking readout.")),
            Describe.Lean(DescribeId.Create("saturated-prefix"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_prefix"),
                H("Literal occupied-prefix saturation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Literal occupied-prefix saturation for the actual firstFree parking process."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("park-aux-filled"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.parkAux_filled"),
                H("Forced chronological parking after saturation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Forced chronological parking after saturation for the actual firstFree parking process."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("saturated-suffix"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_suffix"),
                H("Exact actual suffix landing vector"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact actual suffix landing vector for the actual firstFree parking process."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("saturated-suffix-inverse"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_suffix_inverse"),
                H("Unique suffix reconstruction by literal displacement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Unique suffix reconstruction by literal displacement for the actual firstFree parking process."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dis-prefix"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.dis_prefix"),
                H("Exact displacement prefix extraction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact displacement prefix extraction for the actual literal parking readout."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("saturated-equal-suffix"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_equal_suffix"),
                H("Equal saturated displacement forces equal preference suffix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equal saturated displacement forces equal preference suffix for the actual literal parking readout."))), DescribeRole.Theorem)
        )));
}
