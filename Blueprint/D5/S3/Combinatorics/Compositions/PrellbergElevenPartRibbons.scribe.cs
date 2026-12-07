using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergElevenPartRibbonsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Saturated local ribbons partition the proper nonempty cut subsets of an eleven-slot block.",
        H("Eleven-slot local ribbon partitions"),
        Blocks(
            Describe.Lean(DescribeId.Create("local-cut-subset"),
                DeclarationHandle.Create(Owner + "Local"),
                H("The local subset"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A local vertex lists the chosen positions in strictly increasing order. "
                    + "It has the prescribed length and its positions range from zero to ten."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("local-cut-ribbon"),
                DeclarationHandle.Create(Owner + "localRibbon"),
                H("The selected local ribbon"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Each row records its initial cuts followed by the indices of ten unit "
                        + "increments. For subset sizes one through five, the five tables have "
                        + "1, 5, 15, 30 and 42 paths. A subset of size six through ten uses the "
                        + "table for the complementary size, with all unchosen positions reflected "
                        + "by the map i↦10−i.")),
                    Paragraph(
                        Ref(Owner + "checked"),
                        Text(" proves that the fixed table passes kernel replay for every subset "
                            + "size a with 1≤a≤10. After lexicographic sorting, the flattened "
                            + "vertices equal all length-a sublists of 0 through 10, with "
                            + "multiplicities. For every path, the checker verifies eleven "
                            + "vertices and requires every adjacent pair to be coordinatewise "
                            + "nondecreasing with a sum increase of one.")),
                    Paragraph(Text(
                        "The selected ribbon uses acceptance to give a unique path through each "
                        + "local vertex and consecutive sums along that path. The singleton "
                        + "table, whose path runs from [0] through [10], supplies the local "
                        + "validity used in the correction-axis proof. The uniform composition "
                        + "identity uses the ribbon laws to partition the cuts and transport "
                        + "their weights."))),
                DescribeRole.Definition))));
}
