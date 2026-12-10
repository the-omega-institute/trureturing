using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class BlecherIlluminationCountsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/BlecherIlluminationCounts.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/blecher2025casting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An additive identity relating square-cell counts to node counts at consecutive weights.",
        H("Counting lit cells by marked objects"),
        Blocks(
            Describe.Lean(DescribeId.Create("total-cells-add-total-nodes-succ"),
                DeclarationHandle.Create(Owner + "totalCells_add_totalNodes_succ"),
                H("Additive identity for the total lit-cell count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For every natural n, the lit-cell count at n + 2 plus the lit-node count at n + 1 "
                        + "equals the lit-node counts at n + 2 and n plus 2 to the power n. Partition marked "
                        + "nodes at weight n + 1 into top and interior marks. Top marks are strict records. "
                        + "Lowering an interior marked part by one gives a marked node of weight n. For the "
                        + "cell correction, lowering a marked nonfirst jump of size at least two gives a "
                        + "nonfirst record at weight one smaller. Each positive-weight composition "
                        + "contributes one first record."))),
                DescribeRole.Theorem))));
}
