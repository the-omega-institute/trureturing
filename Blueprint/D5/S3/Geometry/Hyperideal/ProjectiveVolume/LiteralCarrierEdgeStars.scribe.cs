using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class LiteralCarrierEdgeStarsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal sorted edge stars and endpoint fibres.",
        H("Literal sorted edge stars and endpoint fibres"),
        Blocks(
            Describe.Lean(DescribeId.Create("actual-sorted-stars"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars.actual_sorted_stars"),
                H("The 25 actual owner rows give closed cyclic stars"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each original owner row of the fixed 160-tetrahedron carrier, expand the existing physical sector list using the registered face moves. The finite check gives 25 owner rows, nonempty distinct cyclic sector lists of twice each original row length, every index below 160, and both forward and reverse adjacent seam checks with alternating carrier halves."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-occurrence-partition"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars.actual_occurrence_partition"),
                H("All actual edge occurrences are covered once by their pair-specific stars"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each of the six owner pairs has a flattened cyclic tour list of length 160 covering every carrier index. The finite check uses the existing registered carrier data directly."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("consecutive-endpoint-flags"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars.consecutive_endpoint_flags"),
                H("The two complementary endpoint labels persist through each adjacent seam"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each owner row and each of its two complementary vertex labels, the forward and reverse seam moves carry the literal endpoint flags between consecutive sectors with the same vertex label."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-totals"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars.literal_totals"),
                H("The finite carrier has 960 incident sectors and 1920 endpoint flags"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact totals are 960 sector occurrences, 50 star-endpoint labels and 1920 sector-endpoint flags. These incidence certificates concern the literal cell inventory. A geometric development and the local quotient topology require further geometric arguments."))), DescribeRole.Theorem))));
}
