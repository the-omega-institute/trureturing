using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class OneExchangeControllerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController";

    private static DocumentBlock.Describe Theorem(string name, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create($"{Module}.{name}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-state instruction words require exactly one shared exchange of axes zero and one.",
        H("One shared axis exchange for the six-state controller"),
        Blocks(
            Paragraph(Text("The inputs are the original state and scanned symbol words. The outputs encode "
                + "the next state and the operation, with the word pair zero and thirteen for a true halt.")),
            Theorem("no_local_output", "Neither word is axis local",
                "The inputs at state zero and state four on a blank agree on axis zero. The next states "
                + "differ there. At state zero, a blank and a separator agree on axis one, but the "
                + "operation codes seven and eight differ there. Any finite circuit without an axis "
                + "exchange can be unfolded into fixed terms, each of which preserves axis agreement."),
            Theorem("routed_eq", "Packing two ordinary words for one exchange",
                "For any two ordinary words, the lifted symbol has unit multiplier and the original "
                + "symbol as its shift. Composing it after the halfword swap of the state packs their "
                + "digits into separate halves. This equals their indicated packed XOR. The exchange "
                + "acts on both halves at once, and the lifted symbol is also used to recover the symbol."),
            Theorem("controlWords_eq_table", "Agreement with the compiled instruction",
                "For every state and every scanned symbol, both words of the fixed circuit equal "
                + "the compiled instruction words. Each of the first two axes has access to the low "
                + "state digit, the high state digit and the symbol. The circuit evaluates a polynomial "
                + "in these digits over the four-element field for each output. Its constants and gates "
                + "are fixed before the inputs arrive. Both outputs use the same exchanged word."),
            Paragraph(Text("Count composition, halfword swap and axis exchange as single gates. "
                + "The routing uses 25 gates. Twelve cubics use six compositions each, with three "
                + "shared products of the symbol and a leading coefficient. Ten combinations of a "
                + "product and a sum use five gates each. This gives 112 compositions, 31 halfword "
                + "swaps and one axis exchange, with depth 30 and 26 distinct word constants.")),
            Paragraph(Text("Evaluate the state before the operation. Within each output, evaluate "
                + "the six cubics in order three, two, one, zero, five, four and combine them as "
                + "their operands become available. Allocating each result before releasing its "
                + "last-used operands takes at most nine temporary words, excluding inputs, constants "
                + "and the two output slots. The table has 48 words. The minimum concerns axis "
                + "exchanges alone.")))));
}
