using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.HexagonalCirclePacking;

internal sealed class TraceGradeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/HexagonalCirclePacking/TraceGrade";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barilramirez2026hexagonalpacking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first-return grade equals the size of the finite set of lower centres of odd tangencies.",
        H("Counting distinct lower centres of packing walks"),
        Blocks(
            Node("hex-packing-tracegrade-lowercenters", "lowerCenters", "lowerCenters", DescribeRole.Definition, "At port L choose the centre one unit to the right and one unit below. At port R choose the centre one unit to the left and one unit below. Use a finite set so repeated centres count once."),
            Node("hex-packing-tracegrade-tracekiss", "traceKiss", "traceKiss", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-tracegrade-arcgradecorrect-criterion", "ArcGradeCorrect", "ArcGradeCorrect", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-tracegrade-arcpacking", "ArcPacking", "ArcPacking", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-tracegrade-arcpackingpathsequiv", "arcPackingPathsEquiv", "arcPackingPathsEquiv", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-tracegrade-lowercenters-append", "lowerCenters_append", "lowerCenters append", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-tracegrade-arcgradecorrect", "arcGradeCorrect", "arcGradeCorrect", DescribeRole.Theorem, "The exact first-return grade equals the number of distinct lower-centre IDs. A nonempty nested part adds the two outer centres. An empty nested part has one outer centre."),
            Node("hex-packing-tracegrade-checkedarcpackingpathsequiv", "checkedArcPackingPathsEquiv", "checkedArcPackingPathsEquiv", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."))));

    private static DocumentBlock Node(
        string id, string declaration, string title, DescribeRole role, string? narrative = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            narrative is null ? Blocks() : Blocks(Paragraph(Text(narrative))), role, resolution);
}
