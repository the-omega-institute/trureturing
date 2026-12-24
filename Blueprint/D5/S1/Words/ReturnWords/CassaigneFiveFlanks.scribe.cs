using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ReturnWords;

internal sealed class CassaigneFiveFlanksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four consecutive visits contain each used flank below the fivefold bound.",
        H("Flanks of consecutive prefix visits"),
        Blocks(
            Paragraph(Text(
                "A visit starts at position s + 1 and has a left letter at s. Its flank consists of that left letter and the right letter immediately after the factor. The visits enumerate all occurrences at positive starts, with the left-letter index s at or beyond the inclusive cut. Uniform recurrence gives a single cut with an earlier representative of every used flank.")),
            Describe.Lean(
                DescribeId.Create("all-flanks-in-four"),
                DeclarationHandle.Create("D5/S1/Words/ReturnWords/CassaigneFiveFlanks.all_flanks_in_four"),
                H("Every used flank occurs in a four-visit window"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Automata/cassaigne2008extremal")),
                Blocks(Paragraph(Text(
                    "For a uniformly recurrent word, take a prefix that occurs at a positive start and a cut beyond a representative of each used flank. If the maximum gap at length n + 2 is strictly smaller than five minimum gaps at length n, then every run of four consecutive visits to the length-n prefix from that cut contains each used flank. A missed flank would bracket the four visits between consecutive copies of one extended factor, forcing a distance of at least five minimum gaps. To compare two starting copies and K subsequent visits, give both copies the same right context of length n + K M(n) + 1, where M(n) is the maximum gap. Their visit offsets then agree from zero through K, and both flank letters agree at visits one through K."))),
                DescribeRole.Theorem))));
}
