using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.SaganSundaramShelling;

internal sealed class RemainderOneOrderingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneOrdering";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/sagansundaram2026orderedsetpartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Recursive atom orders and ranks of the remainder-one posets.", "symbolic-finite-poset-proof"),
        H("Recursive atom orders and ranks of the remainder-one posets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("remainder-one-ordering"),
                DeclarationHandle.Create(Module + ".completed_lex_recursive"),
                H("Lexicographic atoms extend to recursive orders"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The order of the singleton atoms at the bottom is lexicographic. At higher intervals, put the covers above earlier siblings first and use local semimodularity to meet the exchange condition for the selected order.")),
                    Paragraph(Text("Above the bottom, a cover removes exactly d separators. For ground size k + 1, a partition with s separators has rank one plus the integer quotient of k − s by d. Every native maximal partition has rank one plus the quotient of k by d, and the adjoined top has the next rank."))),
                DescribeRole.Theorem))));
}
