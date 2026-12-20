using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.HexagonalCirclePacking;

internal sealed class SchroderFirstReturnDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/HexagonalCirclePacking/SchroderFirstReturn";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barilramirez2026hexagonalpacking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The native words use a horizontal step or a balanced first arch with a tail. The parser preserves the word and semilength.",
        H("Matching returns in native Schröder paths"),
        Blocks(
            Node("hex-packing-schroderfirstreturn-word-criterion", "Word", "Word", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-native", "Native", "Native", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-up", "up", "up", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-down", "down", "down", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-horizontal", "horizontal", "horizontal", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-above", "Above", "Above", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-rise", "rise", "rise", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-fall", "fall", "fall", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-count-up-cons", "count_up_cons", "count up cons", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-count-down-cons", "count_down_cons", "count down cons", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-above-cons", "above_cons", "above cons", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-valid-horizontal", "valid_horizontal", "valid horizontal", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-valid-arch", "valid_arch", "valid arch", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-native-first-return", "native_first_return", "native first return", DescribeRole.Theorem, "Each valid native word is empty, begins with a horizontal step followed by a valid tail, or begins with an up step whose matching down step separates a valid interior and a valid tail. This rules out failure of the matching-return search in the parser."),
            Node("hex-packing-schroderfirstreturn-native-arch-unique", "native_arch_unique", "native arch unique", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-schroder", "Schroder", "Schroder", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-schroder-grade", "grade", "grade", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-schroder-word", "word", "word", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-schroder-valid", "valid", "valid", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-schroder-word-grade", "word_grade", "word grade", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-schroder-parse", "parse", "parse", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-schroderequivnative", "schroderEquivNative", "schroderEquivNative", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-schroderfirstreturn-schroderequivnative-grade", "schroderEquivNative_grade", "schroderEquivNative grade", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."))));

    private static DocumentBlock Node(
        string id, string declaration, string title, DescribeRole role, string? narrative = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            narrative is null ? Blocks() : Blocks(Paragraph(Text(narrative))), role, resolution);
}
