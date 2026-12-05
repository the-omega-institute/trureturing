using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TwoTonedTilings;

internal sealed class TwoTonedCarrierDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/TwoTonedTilings/Carrier.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/davissimay2020twotonedtilings");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-toned tilings with a prescribed terminal white suffix.",
        H("Two-toned boards"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-toned-carrier"),
                DeclarationHandle.Create(Owner + "Tiling"),
                H("Two-toned tilings"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For natural s, r and m, the board has m+r+s cells. "
                    + "Exactly r tiles are red squares and the last s tiles are white. "
                    + "A white tile is encoded by its length minus one. The terminal condition "
                    + "is on tiles, so a terminal white tile may occupy multiple cells."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-toned-count"),
                DeclarationHandle.Create(Owner + "a"),
                H("Tiling count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The count a(s,r,m) is the cardinality of this finite type. "
                    + "A board of b cells has at most b tiles, and each white tile has excess "
                    + "length strictly below b. The tile count and the bounded ordered list "
                    + "therefore encode the board in a finite type."))),
                DescribeRole.Definition))));
}
