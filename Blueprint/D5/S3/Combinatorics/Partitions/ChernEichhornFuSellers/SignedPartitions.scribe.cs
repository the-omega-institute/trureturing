using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers;

internal sealed class CefsSignedPartitionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/cherneichhornfusellers2026pdobijection");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Signed labels and binary expansion on designated odd partitions.",
            "evidence-not-specified-by-formal-manifest"),
        H("The four labels at an occupied odd size"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cefs-signedpartitions-sizeequiv"),
                DeclarationHandle.Create(Module + ".sizeEquiv"), H("Encode one designated size"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("If a copies precede the mark and b follow it, there are a + b + 1 copies and the mark is at "
                        + "position a + 1. At an absent size use two zero multiplicities and two unset bits.")),
                    Paragraph(Text("For the positive and negative labels, use the multiplicities (a,b) and set just the "
                        + "corresponding bit. The first neutral label gives (a,b+1) and no bits. For the second neutral "
                        + "label use (a+1,0) with no bits when b is zero, and (a,b-1) with both bits when b is positive. "
                        + "The pattern of bits recovers the label except when both bits are unset. In that case the second "
                        + "multiplicity distinguishes the first neutral label from the second, and two zeros give absence."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cefs-signedpartitions-signedcolumnsequiv"),
                DeclarationHandle.Create(Module + ".signedColumnsEquiv"), H("Collect the four columns"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Apply the local rule at every occupied odd size, collecting two ordinary odd multiplicity "
                        + "functions and two distinct odd-part sets. A size is present in the decorated partition exactly "
                        + "when at least one column is nonzero there. The weight sums all the copies in the columns, and "
                        + "the signed charge is the positive set size minus the negative set size."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cefs-signedpartitions-glaisherequiv"),
                DeclarationHandle.Create(Module + ".glaisherEquiv"), H("Expand the ordinary columns in binary"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("A set bit at index t of the multiplicity at odd size d contributes the single part 2 to the "
                        + "power t times d. For the inverse, group the distinct parts by odd core and sum the powers of "
                        + "two in each group. The sum of the parts in the expanded row equals the sum of odd sizes counted "
                        + "with their multiplicities."))),
                DescribeRole.Definition))));
}
