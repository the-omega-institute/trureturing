using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKRootRewriteDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKRootRewrite";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite stack controller contracts a marked K or S redex in a bit frame.",
        H("Rewriting a selected redex in reverse postfix order"),
        Blocks(
            Paragraph(Text("The controller reads a stream of packets starting at the selected "
                + "application. Register one holds the preceding bits in reverse order. "
                + "The bit in register three chooses K or S. Registers two and four start empty.")),
            Paragraph(Text("A tree scan starts with one pending marker. Each packet consumes one "
                + "marker and opens as many new positions as it has children. The scan handles "
                + "the entire unary payload of an atom or variable before checking for another "
                + "pending position. An empty marker stack ends the scan at the next tree boundary.")),
            Paragraph(Text("For K the controller discards the first argument it encounters and "
                + "retains the second. For S it transfers the first argument to scratch and "
                + "uses a two-destination bit copy. The second copy is replayed after the "
                + "intervening application and argument. Both branches clear their annotations "
                + "and transfer the rebuilt prefix to register zero above the untouched suffix.")),
            Describe.Lean(
                DescribeId.Create("rewrite-run"),
                DeclarationHandle.Create($"{Module}.rewrite_run"),
                H("Exact execution for every structural K or S redex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any complete argument and annotation trees, any "
                    + "surrounding bits and any fuel, the machine returns no result below "
                    + "the stated instruction count. At and above that count it halts "
                    + "successfully with the contracted stream in register zero and all "
                    + "other registers empty. The count charges for every bit transfer, "
                    + "pending marker, control jump and halt. There is no bound on unary "
                    + "payload length or tree depth."))),
                DescribeRole.Theorem))));
}
