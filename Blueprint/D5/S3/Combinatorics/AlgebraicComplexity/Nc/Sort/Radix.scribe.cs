using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Sort;

internal sealed class RadixDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Radix sort and the check of neighbours", H("Radix sort and the check of neighbours"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Sort/Radix.length_srt"),
                H("length_srt"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Records are pairs of a flag (false: entry of the table, true: lookup) and a key of n letters. After one pass for every letter, records with equal keys are neighbours, in the original order. So every lookup has the key of an entry of the table before it if and only if, after sorting, every lookup has the same key as the record before it.")))))));
}
