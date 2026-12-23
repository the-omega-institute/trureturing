using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ReturnWords;

internal sealed class CassaigneFiveTransitionsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nine deletions violate the positive-scale return-gap rows.",
        H("An obstruction for nine deletions"),
        Blocks(
            Paragraph(Text(
                "Each level consists of a scale and three gaps. Each gap is between one and two times the scale and their sum is at most four times the scale. The scale is nondecreasing and grows by at most a factor of two in one step. Deletion of the first visit merges the old first two gaps into the new first gap and copies the old third gap into the new second gap. Deletion of the second visit keeps the first gap and merges the old last two into the new second gap. In both cases the old sum plus the new scale is at most five times the old scale. Deletion of the third visit keeps the first two gaps and increases the third by at least the old scale.")),
            Describe.Lean(
                DescribeId.Create("nine-impossible"),
                DeclarationHandle.Create("D5/S1/Words/ReturnWords/CassaigneFiveTransitions.nine_impossible"),
                H("Nine successive steps contradict positive initial scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Automata/cassaigne2008extremal")),
                Blocks(Paragraph(Text(
                    "Over a linearly ordered commutative ring, suppose the bounds hold at all ten levels and the corresponding deletion rows hold for each of nine steps. At each contiguous 212 the sum at the second level of the pattern plus the scale at the fourth level is at most five times the scale at the second level. The initial scale cannot be positive. Restriction to contiguous patterns preserves every row and initial positivity. Exact linear combinations exclude short blocks, including 212 by the twice-survival inequality. The resulting prefix rules force a second deletion to have at most four successors and a first deletion to have at most six. A third deletion with at least two successors is followed by a first deletion. In nine steps all three choices for the initial deletion contradict these rules."))),
                DescribeRole.Theorem))));
}
