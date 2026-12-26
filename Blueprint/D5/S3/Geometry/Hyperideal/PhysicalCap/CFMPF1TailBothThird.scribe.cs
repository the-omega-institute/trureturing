using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPF1TailBothThirdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual compulsory two-cut seed branch band 18 to 26", H("Actual compulsory two-cut seed branch band 18 to 26"), Blocks(
            Describe.Lean(DescribeId.Create("third-band-exact"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailBothThird.thirdBand_exact"),
                H("Exact actual closure branch range"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The nine specified first-three-choice prefixes partition their part of the actual two-cut-seeded rooted closure enumeration. Their exact variant lists concatenate to this band table. The final complete enumeration consumes all three verified bands, deduplicates repeated codes, and reverses the cut orientation by swapping the two count registers."))), DescribeRole.Theorem))));
}
