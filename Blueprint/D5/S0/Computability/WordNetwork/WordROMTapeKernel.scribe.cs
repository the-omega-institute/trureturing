using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class WordROMTapeKernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/WordROMTapeKernel";

    private static DocumentBlock Result(string id, string declaration, string title,
        string explanation) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-bit stacks for a complete word-network tape move",
        H("Two-bit stacks for a complete word-network tape move"),
        Blocks(
            Paragraph(Text("The two stacks hold the same nearest-first tape sides as the "
                + "word network. Each cell occupies exactly two bits, including a blank. "
                + "The end of a stack can be read as a blank without adding a stored cell.")),
            Result("two-bit-tape-move", "source_move", "Perform the original move on both stacks",
                "For every source tape, four-symbol write and direction, the finite TM2 statement "
                + "takes the input's two-bit projection to the projection of the original tape "
                + "after that write and move."),
            Result("two-bit-tape-injective", "tapeRails_inj", "Recover both legal tape sides",
                "Any two tapes whose stored cells use the four legal symbols are equal if "
                + "their two-bit encodings agree on both sides. This also recovers the exact "
                + "number of explicit blank cells."),
            Paragraph(Text("This is the movement part of the interpreter. The opcode, valid "
                + "tape and source clock are determined by the surrounding stages.")))));
}
