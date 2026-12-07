using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.WeightedLGV;

internal sealed class CollisionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/WeightedLGV/Collision.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/alexandersson2026leanlgv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The canonical collision has maximum rank, then the least left and right indices. Its rank, indices and vertex are preserved by the tail swap. No ordering of the vertex type is imposed.",
        H("Signed Weighted LGV: Collision"),
        Blocks(
            Node("weighted-lgv-collision-iscollisionvertex", "IsCollisionVertex", "IsCollisionVertex", "A vertex used by two paths of a signed family.", DescribeRole.Definition),
            Node("weighted-lgv-collision-instdecidableiscollisionvertex", "instDecidableIsCollisionVertex", "instDecidableIsCollisionVertex", "Source-equivalent instance instDecidableIsCollisionVertex, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Definition),
            Node("weighted-lgv-collision-collisionvertices", "collisionVertices", "collisionVertices", "The finite set of vertices at which a path family intersects.", DescribeRole.Definition),
            Node("weighted-lgv-collision-mem-collisionvertices", "mem collisionVertices", "mem_collisionVertices", "Source-equivalent theorem mem_collisionVertices, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-exists-collisionvertex-iff-not-signedvertexdisjoint", "exists collisionVertex iff not signedVertexDisjoint", "exists_collisionVertex_iff_not_signedVertexDisjoint", "A family is non-disjoint exactly when it has a collision vertex.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-collisionvertices-nonempty-of-not-signedvertexdisjoint", "collisionVertices nonempty of not signedVertexDisjoint", "collisionVertices_nonempty_of_not_signedVertexDisjoint", "Source-equivalent theorem collisionVertices_nonempty_of_not_signedVertexDisjoint, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-collisionranks", "collisionRanks", "collisionRanks", "Ranks at which two paths in the family meet.", DescribeRole.Definition),
            Node("weighted-lgv-collision-collisionranks-nonempty-of-not-signedvertexdisjoint", "collisionRanks nonempty of not signedVertexDisjoint", "collisionRanks_nonempty_of_not_signedVertexDisjoint", "Source-equivalent theorem collisionRanks_nonempty_of_not_signedVertexDisjoint, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionrank", "firstCollisionRank", "firstCollisionRank", "The largest rank at which two paths meet.", DescribeRole.Definition),
            Node("weighted-lgv-collision-firstcollisionrank-mem", "firstCollisionRank mem", "firstCollisionRank_mem", "Source-equivalent theorem firstCollisionRank_mem, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-collisionrank-le-firstcollisionrank", "collisionRank le firstCollisionRank", "collisionRank_le_firstCollisionRank", "Every collision rank is at most the first collision rank.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-hascollisionatrank", "HasCollisionAtRank", "HasCollisionAtRank", "Paths i < j meet at a vertex of rank r.", DescribeRole.Definition),
            Node("weighted-lgv-collision-instdecidablehascollisionatrank", "instDecidableHasCollisionAtRank", "instDecidableHasCollisionAtRank", "Source-equivalent instance instDecidableHasCollisionAtRank, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Definition),
            Node("weighted-lgv-collision-leftindicesatrank", "leftIndicesAtRank", "leftIndicesAtRank", "Left indices participating in a collision at rank r.", DescribeRole.Definition),
            Node("weighted-lgv-collision-rightindicesatrank", "rightIndicesAtRank", "rightIndicesAtRank", "Right indices meeting i at rank r.", DescribeRole.Definition),
            Node("weighted-lgv-collision-exists-collision-at-firstrank", "exists collision at firstRank", "exists_collision_at_firstRank", "Source-equivalent theorem exists_collision_at_firstRank, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-leftindicesatfirstrank-nonempty", "leftIndicesAtFirstRank nonempty", "leftIndicesAtFirstRank_nonempty", "Source-equivalent theorem leftIndicesAtFirstRank_nonempty, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionleft", "firstCollisionLeft", "firstCollisionLeft", "The least left index in a collision of maximum rank.", DescribeRole.Definition),
            Node("weighted-lgv-collision-firstcollisionleft-mem", "firstCollisionLeft mem", "firstCollisionLeft_mem", "Source-equivalent theorem firstCollisionLeft_mem, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-rightindicesatfirstrank-nonempty", "rightIndicesAtFirstRank nonempty", "rightIndicesAtFirstRank_nonempty", "Source-equivalent theorem rightIndicesAtFirstRank_nonempty, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionright", "firstCollisionRight", "firstCollisionRight", "The least right index meeting the selected left path at maximum rank.", DescribeRole.Definition),
            Node("weighted-lgv-collision-firstcollisionright-mem", "firstCollisionRight mem", "firstCollisionRight_mem", "Source-equivalent theorem firstCollisionRight_mem, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollision-hascollisionatrank", "firstCollision hasCollisionAtRank", "firstCollision_hasCollisionAtRank", "Source-equivalent theorem firstCollision_hasCollisionAtRank, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionvertex", "firstCollisionVertex", "firstCollisionVertex", "The unique vertex at the selected rank on the selected two paths.", DescribeRole.Definition),
            Node("weighted-lgv-collision-firstcollisionleft-lt-right", "firstCollisionLeft lt right", "firstCollisionLeft_lt_right", "Source-equivalent theorem firstCollisionLeft_lt_right, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionvertex-spec", "firstCollisionVertex spec", "firstCollisionVertex_spec", "Source-equivalent theorem firstCollisionVertex_spec, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-hascollisionatrank-swapsignedfamilyat-iff", "hasCollisionAtRank swapSignedFamilyAt iff", "hasCollisionAtRank_swapSignedFamilyAt_iff", "Swapping at a collision of rank r preserves every collision predicate at that same rank.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-leftindicesatrank-swapsignedfamilyat", "leftIndicesAtRank swapSignedFamilyAt", "leftIndicesAtRank_swapSignedFamilyAt", "Source-equivalent theorem leftIndicesAtRank_swapSignedFamilyAt, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-rightindicesatrank-swapsignedfamilyat", "rightIndicesAtRank swapSignedFamilyAt", "rightIndicesAtRank_swapSignedFamilyAt", "Source-equivalent theorem rightIndicesAtRank_swapSignedFamilyAt, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-collisionrank-le-of-swapsignedfamilyat", "collisionRank le of swapSignedFamilyAt", "collisionRank_le_of_swapSignedFamilyAt", "A swap at a collision of maximal rank creates no collision of larger rank.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionvertex-rank", "firstCollisionVertex rank", "firstCollisionVertex_rank", "Source-equivalent theorem firstCollisionVertex_rank, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionvertex-mem-left", "firstCollisionVertex mem left", "firstCollisionVertex_mem_left", "Source-equivalent theorem firstCollisionVertex_mem_left, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionvertex-mem-right", "firstCollisionVertex mem right", "firstCollisionVertex_mem_right", "Source-equivalent theorem firstCollisionVertex_mem_right, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-swapatfirstcollision", "swapAtFirstCollision", "swapAtFirstCollision", "Swap the two tails at the canonical first collision.", DescribeRole.Definition),
            Node("weighted-lgv-collision-swapatfirstcollision-not-signedvertexdisjoint", "swapAtFirstCollision not signedVertexDisjoint", "swapAtFirstCollision_not_signedVertexDisjoint", "Source-equivalent theorem swapAtFirstCollision_not_signedVertexDisjoint, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionrank-swapatfirstcollision", "firstCollisionRank swapAtFirstCollision", "firstCollisionRank_swapAtFirstCollision", "The canonical tail swap preserves the maximum collision rank.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionleft-swapatfirstcollision", "firstCollisionLeft swapAtFirstCollision", "firstCollisionLeft_swapAtFirstCollision", "The canonical tail swap preserves the selected left path index.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionright-swapatfirstcollision", "firstCollisionRight swapAtFirstCollision", "firstCollisionRight_swapAtFirstCollision", "The canonical tail swap preserves the selected right path index.", DescribeRole.Theorem),
            Node("weighted-lgv-collision-firstcollisionvertex-swapatfirstcollision", "firstCollisionVertex swapAtFirstCollision", "firstCollisionVertex_swapAtFirstCollision", "The canonical tail swap preserves the selected collision vertex.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
