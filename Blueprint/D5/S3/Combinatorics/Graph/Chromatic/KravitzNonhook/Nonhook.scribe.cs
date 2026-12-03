using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook;

internal sealed class NonhookDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Nonhook";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/kravitz2026epositive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A multipartite witness for a nonhook tuple",
        H("A multipartite witness for a nonhook tuple"),
        Blocks(
            Describe.Lean(DescribeId.Create("transfer-interval"),
                DeclarationHandle.Create(Owner + ".TransferInterval"),
                H("Transfer endpoints"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The first disjunct requires the part at r to be at least two, all rows before l to have strictly larger parts than row l, all rows after r to have strictly smaller parts than row r, and all rows from l through r to have the part at l. The second requires l and r to be the first two rows, with the first part strictly larger and no repeated part of size at least two."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("nonhook-negative-coefficient"),
                DeclarationHandle.Create(Owner + ".nonhook_negative_coefficient"),
                H("Connected transfer witness"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Every positive weakly decreasing tuple λ on Fin (k + 2) with second part at least two admits l < r and positive weakly decreasing shores obtained by a transfer from r to l. The graph has as many vertices as the sum of the parts and is connected. The interval is a maximal constant block of parts at least two, or the endpoints are the first two rows with distinct parts and no part of size at least two is repeated.")),
                    Paragraph(Text("When a repeated block of parts at least two exists, the construction takes a maximal such block. Otherwise it transfers one unit from the second part to the first. At the shore count the Vandermonde coefficient at λ plus the staircase equals minus (r − l) times the product of the factorials of the shore-size multiplicities and is strictly negative."))),
                DescribeRole.Theorem))));
}
