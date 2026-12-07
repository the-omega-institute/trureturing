using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.WeightedLGV;

internal sealed class SignedDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/WeightedLGV/Signed.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/alexandersson2026leanlgv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every finite vertex type with finite hom types, every n including zero, every supplied strictly rank-decreasing quiver and every commutative ring of edge weights, the determinant of the matrix summing all actual paths equals the sum of signed weights of endpoint-inclusive vertex-disjoint families. Repeated endpoints, parallel arrows, trivial paths, zero weights and the zero ring remain in scope. The proof uses the concrete canonical tail swap, not an assumed cancellation certificate. No rank-existence correspondence for all finite DAGs is asserted.",
        H("Signed Weighted LGV: Signed"),
        Blocks(
            Node("weighted-lgv-signed-firstcollisionswap", "firstCollisionSwap", "firstCollisionSwap", "The canonical involution on intersecting signed path families.", DescribeRole.Definition),
            Node("weighted-lgv-signed-signedfamilyweight-swapatfirstcollision", "signedFamilyWeight swapAtFirstCollision", "signedFamilyWeight_swapAtFirstCollision", "Source-equivalent theorem signedFamilyWeight_swapAtFirstCollision, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-signed-swapatfirstcollision-twice", "swapAtFirstCollision twice", "swapAtFirstCollision_twice", "Source-equivalent theorem swapAtFirstCollision_twice, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-signed-swapatfirstcollision-ne", "swapAtFirstCollision ne", "swapAtFirstCollision_ne", "Source-equivalent theorem swapAtFirstCollision_ne, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-signed-firstcollisionswap-involutive", "firstCollisionSwap involutive", "firstCollisionSwap_involutive", "Source-equivalent theorem firstCollisionSwap_involutive, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-signed-det-pathmatrix-eq-sum-signedvertexdisjoint", "det pathMatrix eq sum signedVertexDisjoint", "det_pathMatrix_eq_sum_signedVertexDisjoint", "Source-equivalent theorem det_pathMatrix_eq_sum_signedVertexDisjoint, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
