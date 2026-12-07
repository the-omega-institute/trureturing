using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CycleSystems;

internal sealed class CorryCycleSystemsExclusiveLabelsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unique-union condition forces every cycle-system member of a book to consist of two paths.",
        H("Exclusive path labels in book cycle systems"),
        Blocks(
            Paragraph(Text("Replace each union of whole paths by its set of path labels. The path blocks are disjoint and nonempty, so this replacement is injective and carries edges occurring exactly once to their respective labels.")),
            Paragraph(Text("Every nonempty subfamily has at least two labels occurring exactly once. Removing the row containing one such label gives a deletion induction bounding the number of used labels below by one more than the number of rows. Tightness for the full family forces every row to contain exactly two labels. This gives the book instance of the conclusion of Theorem 3.10."))),
        []));
}
