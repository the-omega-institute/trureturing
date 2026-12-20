using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.HexagonalCirclePacking;

internal sealed class PeaklessMotzkinDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/HexagonalCirclePacking/PeaklessMotzkin";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barilramirez2026hexagonalpacking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four flat colours and a nonempty interior arch model the graded pieces of the packing bijection.",
        H("Four-coloured peakless Motzkin paths and Schröder pairs"),
        Blocks(
            Node("hex-packing-peaklessmotzkin-motzkin", "Motzkin", "Motzkin", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-motzkin-positive", "positive", "positive", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-coloredmotzkin", "ColoredMotzkin", "ColoredMotzkin", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-coloredmotzkin-interior", "interior", "interior", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-coloredmotzkin-interior-grade", "interior_grade", "interior grade", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-schroderpair", "SchroderPair", "SchroderPair", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-motzkin-toschroderpair", "toSchroderPair", "toSchroderPair", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-motzkin-toschroderpair-grade", "toSchroderPair_grade", "toSchroderPair grade", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-motzkinschroderequiv", "motzkinSchroderEquiv", "motzkinSchroderEquiv", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-motzkinschroderequiv-grade", "motzkinSchroderEquiv_grade", "motzkinSchroderEquiv grade", DescribeRole.Theorem, "The grades of the two recursive Schröder paths sum to the input Motzkin grade. Converting those paths to native words preserves each component grade."),
            Node("hex-packing-peaklessmotzkin-nativepair", "NativePair", "NativePair", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-nativepairgrade", "nativePairGrade", "nativePairGrade", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-motzkinnativeequiv", "motzkinNativeEquiv", "motzkinNativeEquiv", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-motzkinnativeequiv-grade", "motzkinNativeEquiv_grade", "motzkinNativeEquiv grade", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-gradefibercongr", "gradeFiberCongr", "gradeFiberCongr", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-peaklessmotzkin-motzkinpathsequiv", "motzkinPathsEquiv", "motzkinPathsEquiv", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."))));

    private static DocumentBlock Node(
        string id, string declaration, string title, DescribeRole role, string? narrative = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            narrative is null ? Blocks() : Blocks(Paragraph(Text(narrative))), role, resolution);
}
