using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.HexagonalCirclePacking;

internal sealed class FirstReturnGrammarDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/HexagonalCirclePacking/FirstReturnGrammar";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barilramirez2026hexagonalpacking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first-return grammar of equations (7) and (8) separates axis excursions from the nonempty elevated blocks.",
        H("The packing grammar and its marked encoding"),
        Blocks(
            Node("hex-packing-firstreturngrammar-grammar", "Grammar", "Grammar", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-firstreturngrammar-grammara", "GrammarA", "GrammarA", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-firstreturngrammar-grammarb", "GrammarB", "GrammarB", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-firstreturngrammar-nonemptygrammar", "NonemptyGrammar", "NonemptyGrammar", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-firstreturngrammar-grammar-grade", "grade", "grade", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-firstreturngrammar-grammar-encode-grade", "encode_grade", "encode grade", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-firstreturngrammar-grammarmotzkinequiv", "grammarMotzkinEquiv", "grammarMotzkinEquiv", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-firstreturngrammar-grammarmotzkinequiv-grade", "grammarMotzkinEquiv_grade", "grammarMotzkinEquiv grade", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-firstreturngrammar-grammarpathsequiv", "grammarPathsEquiv", "grammarPathsEquiv", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."))));

    private static DocumentBlock Node(
        string id, string declaration, string title, DescribeRole role, string? narrative = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            narrative is null ? Blocks() : Blocks(Paragraph(Text(narrative))), role, resolution);
}
