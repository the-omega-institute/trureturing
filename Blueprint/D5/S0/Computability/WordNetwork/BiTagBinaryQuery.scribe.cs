using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagBinaryQueryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagBinaryQuery";

    private static DocumentBlock Result(string id, string declaration, string title,
        string explanation) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Balanced binary arguments for the numerical universal query",
        H("Balanced binary arguments for the numerical universal query"),
        Blocks(
            Paragraph(Text("The wrapper keeps the selected program and builds code for "
                + "its argument from the binary digits. It splits the digits into halves, "
                + "computes the high half first, then applies the low half. The existing "
                + "query mechanism loads the wrapper with argument zero.")),
            Result("exact-binary-query", "exact_application", "Preserve the complete partial result",
                "For every numerical program and natural argument, decoding the wrapped "
                + "query and applying it to zero gives exactly the original program's "
                + "partial evaluation at the argument. Values and undefined results agree."),
            Result("binary-query-depth", "application_depth", "Bound the wrapper syntax depth",
                "For every numerical program and natural argument, the wrapper has depth "
                + "at most one plus the larger of the program's depth and six plus the "
                + "base-two ceiling logarithm of the argument's binary length. Depth counts "
                + "constructor edges. The binary representation of zero is empty."),
            Paragraph(Text("These claims concern the syntax and its partial semantics. "
                + "The physical production-table space and the original interpreter's "
                + "search through successive numerical fuel values are separate costs.")))));
}
