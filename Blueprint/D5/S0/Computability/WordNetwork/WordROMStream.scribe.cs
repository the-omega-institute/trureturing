using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class WordROMStreamDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bounded replay from the original two-word ROM",
        H("Bounded replay from the original two-word ROM"),
        Blocks(
            Paragraph(Text("Each state contributes the four possible scanned-symbol rows in order. "
                + "Each row contains its original two words. The replay checks state and symbol "
                + "bounds, decodes the selected row and performs the original local tape update.")),
            Describe.Lean(
                DescribeId.Create("flat-rom-exact-replay"),
                DeclarationHandle.Create("D5/S0/Computability/WordNetwork/WordROMStream.execute_eq"),
                H("Preserve the complete result at each fuel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite word-network program, input configuration "
                    + "and natural fuel, replay from its flattened two-word ROM is exactly the "
                    + "original bounded run. This includes exhaustion, faults and both halt "
                    + "decisions with the complete two-sided tape."))),
                DescribeRole.Theorem),
            Paragraph(Text("The equality compares executions of the logical word network. "
                + "The physical machine requires a separate compilation and timing argument.")))));
}
