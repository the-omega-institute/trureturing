using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKPostfixLabelsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKPostfixLabels";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A postfix stack traversal records reducibility and application choices while reversing packets.",
        H("Recording the choices for a leftmost outermost search"),
        Blocks(
            Paragraph(Text("The input stack holds only postfix bits. The controller reads each "
                + "packet, preserving its contents while reversing packet order. Type and "
                + "context packets leave the term labels alone. Each variable, K or S "
                + "packet starts a new label.")),
            Paragraph(Text("A label has a reducibility bit followed by a unary code. The six "
                + "codes distinguish a neutral head, bare K, bare S, S with one argument, "
                + "K with one argument and S with two. At an application the argument "
                + "label is above the function label. The controller combines the flags "
                + "and gives a saturated function head precedence over both child flags.")),
            Paragraph(Text("The two decision bits distinguish a K or S contraction from "
                + "descent into the function or argument. The function takes priority "
                + "when both children can reduce. A false top flag stops the search "
                + "before any decision is followed.")),
            Describe.Lean(
                DescribeId.Create("traversal-run"),
                DeclarationHandle.Create($"{Module}.traversal_run"),
                H("Exact execution on structural postfix inputs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every fuel below the stated threshold the machine "
                    + "has no result. At the threshold and above it returns the reversed "
                    + "packets, final label and decision stream in registers one, two and "
                    + "three. Registers zero and four are empty. The final reducibility "
                    + "bit is true exactly when the input term admits a step. This includes "
                    + "open terms and arbitrarily long unary payloads."))),
                DescribeRole.Theorem))));
}
