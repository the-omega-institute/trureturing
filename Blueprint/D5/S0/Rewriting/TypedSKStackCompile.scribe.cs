using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKStackCompileDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKStackCompile";

    private static DocumentBlock Result(string id, string declaration, string title,
        string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The existing stack compiler's concrete state budget for a word-network checker.",
        H("State capacity of the compiled stack controller"),
        Blocks(
            Result("target-state-count", "targetStateCount", "Count the complete finite table",
                "For Q source control labels and k additional registers, the compiler has "
                + "Q(3k + 38) + k + 13 target states. The count includes initialization, the "
                + "controller's finish labels and the padding from the product encodings. It is "
                + "a count of actual finite state indices in the compiled program."),
            Result("fits-state-word", "fitsStateWord", "Fit the word-network state domain",
                "A compiled controller fits the word-network state word exactly when its source "
                + "state and register counts satisfy this inequality. The calculation concerns "
                + "control. The tape may grow with the input."),
            Result("run-word-network", "run_word_network", "Transfer a successful stack execution",
                "The actual compiled word program halts with the same decision, and its decoded "
                + "tape has the original output register as its bit prefix. The stack compiler "
                + "bounds the target time. Each logical target tick adds at most two explicit "
                + "tape words, giving a bound from the input length and the target time."),
            Result("syntax-frame-state-count", "syntaxFrameMachine_state_count",
                "Count the states of the framing pass",
                "The framing pass reads the original three-bit headers and unary payloads "
                + "using a stack of frame kinds. It has 37 source labels and one extra "
                + "register, which compile to 1531 target states. Type values and their "
                + "equality checks require separate instructions."),
            Result("syntax-frame-total", "syntaxFrameMachine_total",
                "Bound the time of the framing pass",
                "Each input instruction consumes a bit or reaches an earlier control label. "
                + "Every other continuing instruction decreases a fixed rank of its label. "
                + "Together they give a halting bound of sixteen times the bit count plus eight."),
            Result("syntax-frame-word-halt", "syntaxFrameMachine_word_halt",
                "Run the framing pass on the word tape",
                "Both complete and incomplete syntax bring the compiled word program to a real "
                + "halt. The state, time and tape bounds use the finite table of the framing pass."),
            Result("frame-comparison-agree", "frameComparison_agree",
                "Compare matching framed type payloads",
                "The comparison instructions read two escaped payloads on separate stacks. "
                + "With equal payloads they halt positively after four instructions per bit "
                + "and three final instructions. Both remaining stack suffixes stay intact."),
            Result("frame-comparison-exact", "frameComparison_exact",
                "Reject either kind of frame mismatch",
                "The same instruction bound suffices when a frame ends prematurely relative "
                + "to the other frame or when two corresponding bits differ."),
            Result("frame-comparison-type-equality", "frameComparison_type_eq",
                "Compare complete types",
                "An atom name occupies a unary block and the two children of an arrow are "
                + "unambiguously delimited by their own encodings. The register-level comparison "
                + "therefore decides structural equality on complete encoded types."),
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
            Result("application-arrow", "typeApplication_arrow", "Compare the argument and domain",
                "Given a function type with an arrow at its head, the application program "
                + "returns precisely the decision of structural equality of its domain and "
                + "the argument type. On equality it returns the codomain while preserving "
                + "both remaining words."),
            Result("application-atom", "typeApplication_atom", "Reject an atomic function type",
                "An atom cannot supply the arrow required by the application instruction. "
                + "The decision is negative after two instructions."),
            Result("arrow-execution", "typeArrow_exec", "Construct an arrow from two types",
                "The finite program counts the two type prefixes and reverses each before "
                + "combining them into the ordered arrow encoding. The original stack suffix "
                + "is preserved and the auxiliary registers are cleared."),
            Result("k-execution", "typeK_exec", "Construct the standalone K type",
                "With the two argument types already available in separate registers, this "
                + "constructor adds the type of K to the stack and preserves the two originals. "
                + "The exact execution takes ten times the first prefix length, five times "
                + "the second, and sixteen additional instructions."),
            Result("s-execution", "typeS_exec", "Construct the standalone S type",
                "This constructor reads three already available type registers and adds the "
                + "type of S while preserving all three originals. Its exact execution takes "
                + "fifteen times the first prefix length, ten times the combined lengths of "
                + "the second and third, and forty additional instructions."),
            Result("stack-apply-arrow", "typeStackApply_arrow", "Apply a function on the type stack",
                "The wrapper extracts the argument and the function domain directly from "
                + "one stack. The finite execution tests their structural equality. If they "
                + "agree, the result contains only the codomain and original suffix, with "
                + "empty auxiliary registers."),
            Result("stack-apply-atom", "typeStackApply_atom", "Reject application of an atomic type",
                "When the argument is followed by an atomic function type, the same stack "
                + "wrapper yields a negative execution. The bound includes extracting the "
                + "argument and testing the shape of the function type."),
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
                + "representation and gives a negative execution."),
            Result("read-unary-atom", "readUnary_atom", "Read an atomic type name",
                "The reader consumes the unary payload and its final zero, adds the original "
                + "atom's internal type prefix to the stack and leaves its input suffix "
                + "unchanged. The execution uses twice the name plus four instructions."),
            Result("read-unary-variable", "readUnary_variable", "Read a unary variable index",
                "The reader transfers a unary variable index, including its terminating "
                + "zero, onto the stack without altering either remaining suffix. It runs for "
                + "twice the index plus three instructions."))));
}
