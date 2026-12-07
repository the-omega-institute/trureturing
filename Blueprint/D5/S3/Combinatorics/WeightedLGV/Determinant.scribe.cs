using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.WeightedLGV;

internal sealed class DeterminantDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/WeightedLGV/Determinant.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/alexandersson2026leanlgv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The terminal determinant expansion and cancellation helpers directly consume the pinned Mathlib determinant, product-sum, sigma-sum, subtype-sum and involution APIs. The signed quiver theorem consumes this algebra together with the concrete collision involution; these helpers supply no independent novelty claim.",
        H("Signed Weighted LGV: Determinant"),
        Blocks(
            Node("weighted-lgv-determinant-prod-matrix-apply-eq-sum-familyweight", "prod matrix apply eq sum familyWeight", "prod_matrix_apply_eq_sum_familyWeight", "For a fixed permutation, the product of the corresponding path-matrix entries expands as the sum of weights of all path families realizing that permutation.", DescribeRole.Theorem),
            Node("weighted-lgv-determinant-det-matrix-eq-sum-pathfamilies", "det matrix eq sum pathFamilies", "det_matrix_eq_sum_pathFamilies", "The determinant of the path matrix as a signed sum over permutations and path families.", DescribeRole.Theorem),
            Node("weighted-lgv-determinant-det-matrix-eq-sum-signedpathfamilies", "det matrix eq sum signedPathFamilies", "det_matrix_eq_sum_signedPathFamilies", "The determinant of the path matrix as a single signed sum over all path families with their realized permutation.", DescribeRole.Theorem),
            Node("weighted-lgv-determinant-det-matrix-eq-sum-goodfamilies-of-bad-involution", "det matrix eq sum goodFamilies of bad involution", "det_matrix_eq_sum_goodFamilies_of_bad_involution", "LGV cancellation form. If the complement of Good has a sign-reversing involution, then the determinant is the signed sum over the good path families only. In the classical theorem, Good will be the vertex-disjoint path families, and the involution is the first-intersection tail swap.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
