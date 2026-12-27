using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKCheckRoutingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKCheckRouting";

    private static DocumentBlock Result(string declaration, string title, string text) =>
        Describe.Lean(
            DescribeId.Create("typed-sk-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create($"{Module}.{declaration}"), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite checker dispatches complete token packets through the assembled control graph.",
        H("Routing the finite checker"),
        Blocks(
            Result("op_eq_of_compiled_eq", "Finite operation encoding",
                "The finite-label operation encoding is injective."),
            Result("asProgram_run", "Run the literal stack table",
                "Reading the same table as a stack program preserves the bounded run from every register frame."),
            Result("routed_next", "One routed step",
                "An operation with the prescribed address mapping preserves the successor label and every register."),
            Result("routed_walk", "A routed block",
                "A complete local execution reaches the specified return label with its exact step count and registers."),
            Result("link", "Join continuing executions",
                "Consecutive continuing executions concatenate at their shared label and register frame, with additive step count."),
            Result("header_walk", "Dispatch a complete header",
                "Three bits select the next phase and leave the remaining input and both data stacks unchanged."),
            Result("header_at_end", "Dispatch at end of input",
                "An empty input at the header phase reaches the result phase in one step without changing the registers."),
            Result("packet_append", "Append token streams",
                "Encoding a concatenation of packets is the composition of the two encodings on the same suffix."),
            Result("unary_atom_packet", "Atomic type packet",
                "The original atom packet contains the three header bits, the unary name, its terminal zero and the supplied suffix."),
            Result("type_walk", "Read a type",
                "The checker reads one complete postfix-encoded type and pushes the internal prefix form within the exact type-read bound."),
            Result("context_walk", "Read the assumptions",
                "The checker reads the context prefix, leaves the input suffix available and loads the complete context encoding."),
            Result("variable_hit", "Read an in-range variable",
                "A valid unary index retrieves the selected type and preserves the whole context, within the stated step bound."),
            Result("variable_miss", "Reject an out-of-range variable",
                "An index beyond the context reaches rejection within the stated step bound."),
            Result("application_walk", "Check an application",
                "An atomic function or incompatible argument reaches rejection. A compatible arrow leaves its codomain on the stack."))));
}
