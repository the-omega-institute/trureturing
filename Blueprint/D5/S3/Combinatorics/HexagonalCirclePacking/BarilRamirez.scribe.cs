using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.HexagonalCirclePacking;

internal sealed class BarilRamirezDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barilramirez2026hexagonalpacking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two marked copies of the nonempty packing paths at every positive kissing grade correspond to pairs of native large Schröder paths.",
        H("A direct Schröder bijection for kissing-number grades"),
        Blocks(
            Node("hex-packing-barilramirez-geometricpacking", "GeometricPacking", "GeometricPacking", DescribeRole.Definition, "A member is a nonempty word in the six translated arc types, starting at the origin and finishing on the axis. Its grade is the number of distinct eligible real disk centres. The width is unrestricted."),
            Node("hex-packing-barilramirez-geometricpackingequiv", "geometricPackingEquiv", "geometricPackingEquiv", DescribeRole.Definition, "The identity on arc words changes the geometric kissing count to the equal finite trace grade."),
            Node("hex-packing-barilramirez-geometricpackingpathsequiv", "geometricPackingPathsEquiv", "geometricPackingPathsEquiv", DescribeRole.Definition, "For n > 0, the source is a Boolean mark and a geometric packing path of grade n. The target indexes its two ordered native paths by a split i ≤ n, with semilengths i and n−i. Both inverses are checked."),
            Node("hex-packing-barilramirez-geometricpacking-grade-pos", "geometricPacking_grade_pos", "geometricPacking grade pos", DescribeRole.Theorem, "Every nonempty geometric packing path has at least one kissing disk. The empty pair of native Schröder paths is present at total grade zero."),
            Node("hex-packing-barilramirez-result", "result", "result", DescribeRole.Theorem, "The explicit equivalence gives the direct interpretation asked for after Corollary 11 in both editions. The initial-up first-return decomposition packages an ordered pair as a Schröder path of semilength n+1. Removing an initial horizontal step accounts for the complementary rₙ paths.", new OpenProblemResolutionClaim(ProblemSlugRef.Create("baril-ramirez-hexagonal-packing-schroder"), ResolutionKind.Proved)))));

    private static DocumentBlock Node(
        string id, string declaration, string title, DescribeRole role, string? narrative = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            narrative is null ? Blocks() : Blocks(Paragraph(Text(narrative))), role, resolution);
}
