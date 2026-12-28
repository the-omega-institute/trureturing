using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKStackFramesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKStackFrames";

    private static DocumentBlock Result(string id, string declaration, string title,
        string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite framing primitives preserve complete internal type words and unary payloads.",
        H("Frame comparison and unary readers"),
        Blocks(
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
            Result("read-unary-atom", "readUnary_atom", "Read an atomic type name",
                "The reader consumes the unary payload and its final zero, adds the original "
                + "atom's internal type prefix to the stack and leaves its input suffix "
                + "unchanged. The execution uses twice the name plus four instructions."),
            Result("read-unary-variable", "readUnary_variable", "Read a unary variable index",
                "The reader transfers a unary variable index, including its terminating "
                + "zero, onto the stack without altering either remaining suffix. It runs for "
                + "twice the index plus three instructions."))));
}
