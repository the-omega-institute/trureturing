using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class WordROMDispatchDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Object code for a selected two-word instruction",
        H("Object code for a selected two-word instruction"),
        Blocks(
            Paragraph(Text("The input has five numbers in order. They are the number of "
                + "states, the current state, the scanned symbol and the two words of the "
                + "selected instruction. The fixed code checks state first and scanned symbol "
                + "second, then decodes the supplied row.")),
            Describe.Lean(
                DescribeId.Create("fixed-selected-instruction"),
                DeclarationHandle.Create("D5/S0/Computability/WordNetwork/WordROMDispatch.dispatch_eval"),
                H("Read the action or the first fault"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every state count and four input words, the code returns "
                    + "a state fault if the state lies outside that count, and otherwise a symbol "
                    + "fault if the scanned symbol is outside the four-symbol alphabet. Given "
                    + "both valid fields, the code returns the action read by the original row "
                    + "decoder. Malformed rows, accepting and rejecting halts, and moves with "
                    + "destination, symbol and direction each have distinct encodings."))),
                DescribeRole.Theorem),
            Paragraph(Text("The caller supplies the row. The code covered here does not "
                + "perform indexing or alter the tape.")))));
}
