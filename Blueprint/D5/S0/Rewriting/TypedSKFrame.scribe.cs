using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKFrameDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKFrame";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual SK packet stream selects the leftmost outermost step and restores the original codec.",
        H("From the original packet stream to the selected contraction"),
        Blocks(
            Paragraph(Text("Each packet is obtained by running the codec's token writer "
                + "with an empty tail. The concatenation is exactly the original input. "
                + "Reversing the packet order puts the term before the context and "
                + "places the argument before the function of each application.")),
            Paragraph(Text("The locator gives a root contraction priority over its "
                + "children. When both children can reduce, it selects the function. "
                + "An open head can still lead to a step in an argument.")),
            Describe.Lean(
                DescribeId.Create("frame-run"),
                DeclarationHandle.Create($"{Module}.frame_run"),
                H("The three finite interfaces on every context and term"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the scan threshold the registers are exactly "
                    + "the locator input. The locator has a positive threshold. If "
                    + "the strategy finds no successor, the reversed stream is intact. "
                    + "Otherwise the registers are precisely the root controller entry, "
                    + "and the contracted stream is the reverse packet order of the "
                    + "selected successor in the same context. The packet reversal "
                    + "controller restores the forward codec at its exact threshold. "
                    + "Below each respective threshold the observation is empty."))),
                DescribeRole.Theorem))));
}
