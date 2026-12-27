using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKSharedLoopDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKSharedLoop";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One shared SK control loop has a checked four-symbol quotient on a home tape.",
        H("Sharing the two subtree scans"),
        Blocks(
            Paragraph(Text("The control graph first labels the postfix input and descends "
                + "to a selected application. Both K and S use the same two subtree "
                + "scans. A return bit in register three selects the next operation. "
                + "For annotations, two or three pending positions let a single scan "
                + "consume the entire group.")),
            Paragraph(Text("The machine restores packet order after either a contraction "
                + "or a normal result. A bit distinguishes the return to the label "
                + "scan from a successful halt. These transfers and decisions are "
                + "counted by the same machine as the rewrite.")),
            Paragraph(Text("Each retained control row is checked on blank, both bits "
                + "and separator. The class representative has the same halt bit or "
                + "the same write, move and successor class. The word network has "
                + "3,596 states with four two-word entries per state.")),
            Describe.Lean(
                DescribeId.Create("loop-run"),
                DeclarationHandle.Create($"{Module}.loop_run"),
                H("Whole-tape agreement from the home tape"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any input word and any physical fuel, the "
                    + "network and the uncompressed tape controller give identical "
                    + "observations after encoding the entire tape. This includes "
                    + "fuel exhaustion. Whenever the stack program has halted, the "
                    + "stated sufficient budget guarantees the same decision and "
                    + "the output of register zero. The starting tape already holds "
                    + "the five encoded registers."))),
                DescribeRole.Theorem))));
}
