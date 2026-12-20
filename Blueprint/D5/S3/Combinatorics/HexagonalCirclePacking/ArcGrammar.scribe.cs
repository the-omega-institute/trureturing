using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.HexagonalCirclePacking;

internal sealed class ArcGrammarDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barilramirez2026hexagonalpacking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projection onto native Schröder words locates matching returns. The three tangency ports recover the original arc classes.",
        H("Unique parsing of hexagonal packing walks"),
        Blocks(
            Node("hex-packing-arcgrammar-grammar-arctrace", "arcTrace", "arcTrace", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgrammar-grammar-arcword-nonempty", "arcWord_nonempty", "arcWord nonempty", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgrammar-grammar-arcvalid", "arcValid", "arcValid", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgrammar-arcparsecomplete-criterion", "ArcParseComplete", "ArcParseComplete", DescribeRole.Definition, "Every valid nonempty arc word has exactly one first-return parse."),
            Node("hex-packing-arcgrammar-arcparsecomplete", "arcParseComplete", "arcParseComplete", DescribeRole.Theorem, "Project the arc directions onto a native word, parse the matching returns and recover the letters from their ports."))));

    private static DocumentBlock Node(
        string id, string declaration, string title, DescribeRole role, string? narrative = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            narrative is null ? Blocks() : Blocks(Paragraph(Text(narrative))), role, resolution);
}
