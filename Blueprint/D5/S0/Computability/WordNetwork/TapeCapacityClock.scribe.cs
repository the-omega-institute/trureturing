using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class TapeCapacityClockDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A four-symbol machine can be assessed within an explicit tape-cell limit.",
        H("A finite budget for a tape-cell limit"),
        Blocks(Describe.Lean(
            DescribeId.Create("word-network-tape-capacity-clock"),
            DeclarationHandle.Create("D5/S0/Computability/WordNetwork/TapeCapacityClock.assessment_spec"),
            H("First overrun, original halt, or continued execution"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Fix a program, a legal complete starting configuration and a limit on explicit cells. "
                + "The check uses a budget that counts possible configurations within the limit. "
                + "For each total length it counts all splits at the head, all four-symbol tapes "
                + "and all control states. "
                + "If the check reports an overrun, it gives the first continuing boundary above the limit "
                + "and the exact number of cells there. This can be the starting configuration. "
                + "If it reports a halt, the original run at that budget has the same decision and "
                + "complete tape, and that tape fits the limit. If the check exhausts its budget, the "
                + "original run exhausts every finite budget and every continuing boundary fits the limit. "
                + "A fault result is impossible for a legal start."))),
            DescribeRole.Theorem))));
}
