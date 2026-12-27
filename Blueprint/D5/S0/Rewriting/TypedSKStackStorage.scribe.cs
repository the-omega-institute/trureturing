using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKStackStorageDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKStackStorage";

    private static DocumentBlock Result(string id, string declaration, string title,
        string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The storage operations split and select complete types, maintain the context, and write a canonical result.",
        H("Type stacks, context frames and result encoding"),
        Blocks(
            Result("typed-sk-unary-atom-packet", "unary_atom_packet", "Atomic type packet",
                "The original atom packet contains the three header bits, the unary name, its terminal zero and the supplied suffix."),
            Result("typed-sk-unary-variable-packet", "unary_variable_packet", "Variable packet",
                "The variable header is followed by the same unary payload and suffix as an atom. "
                + "Framing and type checking use this packet equality."),
            Result("token-fold", "putTokens_eq_foldr", "Serialize a sequence of tokens",
                "Folding the original token encoder from the empty suffix gives the complete original bit sequence."),
            Result("type-segment-run", "typeSegment_run", "Split a concatenation of internal types",
                "The machine starts with one pending subtree. An arrow replaces the current "
                + "subtree with two, and an atom reads its unary name through the terminating "
                + "zero. The first complete type is reversed onto the destination. The input "
                + "suffix and the earlier contents of the destination are preserved."),
            Result("frame-index-hit", "frameIndex_hit", "Select a context frame by unary index",
                "Each pending index bit moves one complete frame to the saved register. "
                + "The selected frame is then moved to a separate register. Reverse order "
                + "records the exact bits for both moves and leaves all subsequent input intact."),
            Result("frame-index-miss", "frameIndex_miss", "Reject an index beyond the last frame",
                "After all available frames have been moved, attempting to read another "
                + "frame returns a negative halt, both at the boundary and with unused index bits."),
            Result("delimited-segment", "delimitedTypeSegment_run", "Split a type with pending input",
                "A delimiter separates the pending word from the markers used during traversal. "
                + "The complete type is reversed onto the destination in two plus its prefix "
                + "cost plus one instructions. The original suffix, saved word and pending "
                + "markers are preserved."),
            Result("type-result", "typeResult_exec", "Write the original accepted type code",
                "Starting from the complete internal type prefix, the program writes the "
                + "codec's accepted result on the source register. The two other registers "
                + "are empty at both endpoints."),
            Result("context-bind", "contextBind_exec", "Add a typed context entry",
                "The binder moves the complete internal type to the beginning of the context "
                + "representation, clearing the source and scratch registers. The bound is "
                + "five times the type prefix length plus five instructions."),
            Result("context-variable-hit", "contextVariable_hit", "Find a type by its context index",
                "The number of unary index bits equals the number of preceding entries. "
                + "The finite execution returns the exact selected type on the stack, preserves "
                + "the complete original context and clears both scratch registers."),
            Result("context-variable-miss", "contextVariable_miss", "Reject an unbound context index",
                "An index with at least as many unary bits as there are context entries "
                + "cannot select a type. The bound depends only on the length of the context "
                + "representation and gives a negative execution."))));
}
