using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKSharedPassDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKSharedPass";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The shared SK loop executes the selected step and returns the exact normal form in the original codec.",
        H("One round and the final readout"),
        Blocks(
            Paragraph(Text("The shared machine takes the original context and term "
                + "stream on register zero. The label scan and locator transfer control "
                + "at their successful exits. The normal exit has a separate path "
                + "through the two transfers and the clearing of the auxiliary registers.")),
            Paragraph(Text("After a contraction the packet controller restores forward "
                + "order. Its return bit selects the next scan. On the normal branch "
                + "the same restoration ends in a successful halt.")),
            Describe.Lean(
                DescribeId.Create("pass-run"),
                DeclarationHandle.Create($"{Module}.pass_run"),
                H("Exact fuel composition and normalization"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every context and term, a selected successor "
                    + "has a positive instruction count. The actual stack controller "
                    + "returns to its entry state with the exact successor frame in "
                    + "that many steps. Subtracting that count from any fuel gives the "
                    + "remaining observation on that frame. A normal term has a positive "
                    + "threshold for returning its "
                    + "original encoding. For each well-typed term the strategy reaches "
                    + "a normal form of the same type. The machine returns its full "
                    + "context and term encoding on register zero with the other "
                    + "registers empty, and gives no result at smaller fuel."))),
                DescribeRole.Theorem))));
}
