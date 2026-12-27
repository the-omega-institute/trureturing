using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKWordProgressDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKWordProgress";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual typed SK word program reaches the next synchronized frame by positive local steps.",
        H("Word-level synchronization for a selected reduction"),
        Blocks(Describe.Lean(
            DescribeId.Create("word-progress"),
            DeclarationHandle.Create($"{Module}.word_progress"),
            H("A complete source round takes positive word ticks"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("The loader uses the original context and term bytes. At a synchronization "
                    + "point the head is at the home position with the source frame on stack zero and "
                    + "the auxiliary registers empty. Explicit outer blank cells may remain.")),
                Paragraph(Text("The scan, location, contraction and restoration follow the actual "
                    + "stack table. Each stack instruction advances the single tape by a finite positive "
                    + "sequence of local moves. At each move the checked control quotient preserves "
                    + "the instruction and continues on the same represented tape.")),
                Paragraph(Text("The resulting path gives every selected source step an actual successor "
                    + "configuration of the fixed word machine. Each tick on the path is successful. "
                    + "The terminal observation and normalization statement are supplied separately "
                    + "by the shared loop's terminal theorem."))),
            DescribeRole.Theorem))));
}
