using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.WeightedLGV;

internal sealed class PathDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/WeightedLGV/Path.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/alexandersson2026leanlgv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact-length paths are enumerated by their final arrow; a supplied strictly decreasing natural rank bounds every actual quiver path, including the trivial path. Finite hom types preserve parallel arrows.",
        H("Signed Weighted LGV: Path"),
        Blocks(
            Node("weighted-lgv-path-exactlength", "ExactLength", "ExactLength", "Paths of exactly n edges from a to b.", DescribeRole.Definition),
            Node("weighted-lgv-path-exactlengthsuccequiv", "exactLengthSuccEquiv", "exactLengthSuccEquiv", "A positive-length path is uniquely a shorter path followed by its last edge.", DescribeRole.Definition),
            Node("weighted-lgv-path-finite-exactlength", "finite exactLength", "finite_exactLength", "Exact-length paths are finite when vertices and edge types are finite.", DescribeRole.Theorem),
            Node("weighted-lgv-path-instfintypeexactlength", "instFintypeExactLength", "instFintypeExactLength", "A canonical noncomputable enumeration of exact-length paths.", DescribeRole.Definition),
            Node("weighted-lgv-path-boundedpathsequivsigma", "boundedPathsEquivSigma", "boundedPathsEquivSigma", "Uniformly bounded paths are indexed by their exact length.", DescribeRole.Definition),
            Node("weighted-lgv-path-instfintypeboundedpaths", "instFintypeBoundedPaths", "instFintypeBoundedPaths", "Uniformly bounded paths form a finite type.", DescribeRole.Definition),
            Node("weighted-lgv-path-length-add-rank-le", "length add rank le", "length_add_rank_le", "Along a path in a strictly rank-decreasing quiver, length plus final rank is at most initial rank.", DescribeRole.Theorem),
            Node("weighted-lgv-path-equivboundedpathsofrank", "equivBoundedPathsOfRank", "equivBoundedPathsOfRank", "In a strictly rank-decreasing quiver, every path has the source-rank bound.", DescribeRole.Definition),
            Node("weighted-lgv-path-fintypeofrank", "fintypeOfRank", "fintypeOfRank", "A canonical noncomputable enumeration of all paths in a strictly rank-decreasing finite quiver.", DescribeRole.Definition)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
