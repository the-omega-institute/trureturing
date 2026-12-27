using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKTerminalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKTerminal";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The shared SK word network returns the original context and the unique selected normal form.",
        H("Reading the normal form from the physical tape"),
        Blocks(
            Paragraph(Text("The input has the codec's context and term bits in register "
                + "zero and four empty auxiliary registers. The target starts on that "
                + "encoded home tape. A sufficient physical budget follows from the "
                + "stack instruction count and the simulation bound.")),
            Paragraph(Text("An earlier successful observation persists with more fuel. "
                + "This makes it possible to isolate the first physical halt within "
                + "the sufficient budget. The output is read from the final head "
                + "through the first non-bit symbol.")),
            Describe.Lean(
                DescribeId.Create("terminal-run"),
                DeclarationHandle.Create($"{Module}.terminal_run"),
                H("A complete observation for every well-typed input"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Below the first halt the network reports fuel "
                    + "exhaustion. At and above it the network returns the same "
                    + "successful observation including the complete tape. The bit "
                    + "prefix decodes to the original context and a normal term of "
                    + "the original type. Any terminating sequence of selected steps "
                    + "ending in a normal term has that same result."))),
                DescribeRole.Theorem))));
}
