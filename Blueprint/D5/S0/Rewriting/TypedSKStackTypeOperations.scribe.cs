using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKStackTypeOperationsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKStackTypeOperations";

    private static DocumentBlock Result(string id, string declaration, string title,
        string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The stack programs construct annotated types and implement the type check for application.",
        H("Finite type operations"),
        Blocks(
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
                + "argument and testing the shape of the function type."))));
}
