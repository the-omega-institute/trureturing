using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKTokenTurnDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKTokenTurn";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite stack controller reverses marked blocks with an exact fuel threshold.",
        H("Reversing a sequence of marked blocks"),
        Blocks(
            Paragraph(Text("A block begins with a three-bit header. When both outer bits "
                + "are zero, a unary payload follows, consisting of any number of ones "
                + "and a terminating zero. The other six headers stand alone.")),
            Paragraph(Text("The fixed controller has 35 states and three Boolean stacks. "
                + "It reads the input from register zero, storing complete blocks in "
                + "reverse order on register one. For a unary payload it pushes the "
                + "terminator first, then one bit for each one it reads. It pushes the "
                + "header from last bit to first. Two transfers through register two "
                + "return the result to register zero.")),
            Describe.Lean(
                DescribeId.Create("turn-run"),
                DeclarationHandle.Create($"{Module}.turn_run"),
                H("Exact execution on complete blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite list of complete blocks, let n be "
                    + "the bit length of their concatenation. With at least six times n "
                    + "plus four instructions of fuel the machine halts successfully. "
                    + "Register zero contains the concatenation in reverse block order "
                    + "with every block intact. Both other registers are empty. Smaller "
                    + "fuel gives no observation, even for an empty input."))),
                DescribeRole.Theorem),
            Paragraph(Text("Each bit pays for one pop and one push in each of the three "
                + "passes. Each pass ends with one empty pop, and the final halt costs "
                + "one instruction. An incomplete header or a missing unary terminator "
                + "leads to the rejecting halt.")))));
}
