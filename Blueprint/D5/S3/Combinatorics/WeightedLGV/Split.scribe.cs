using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.WeightedLGV;

internal sealed class SplitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/WeightedLGV/Split.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/alexandersson2026leanlgv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict rank decrease gives unique splitting at a visited vertex. Exchanging the two suffixes restores both paths when repeated and preserves their combined multiplicative weight.",
        H("Signed Weighted LGV: Split"),
        Blocks(
            Node("weighted-lgv-split-mem-vertices-comp-iff", "mem vertices comp iff", "mem_vertices_comp_iff", "The vertices of a composite path are the union of the vertices of its two parts. The joining vertex is present in the right-hand part.", DescribeRole.Theorem),
            Node("weighted-lgv-split-vertices-nodup", "vertices nodup", "vertices_nodup", "A path in a strictly ranked quiver visits each vertex at most once.", DescribeRole.Theorem),
            Node("weighted-lgv-split-rank-mem-le-start", "rank mem le start", "rank_mem_le_start", "The rank of every vertex visited by a path is at most its initial rank.", DescribeRole.Theorem),
            Node("weighted-lgv-split-eq-start-of-mem-vertices-of-rank-eq", "eq start of mem vertices of rank eq", "eq_start_of_mem_vertices_of_rank_eq", "A vertex of the same rank as the start of a ranked path is that start.", DescribeRole.Theorem),
            Node("weighted-lgv-split-eq-end-of-mem-vertices-of-rank-eq", "eq end of mem vertices of rank eq", "eq_end_of_mem_vertices_of_rank_eq", "A vertex of the same rank as the end of a ranked path is that end.", DescribeRole.Theorem),
            Node("weighted-lgv-split-eq-of-mem-vertices-of-rank-eq", "eq of mem vertices of rank eq", "eq_of_mem_vertices_of_rank_eq", "A ranked path contains at most one vertex of each rank.", DescribeRole.Theorem),
            Node("weighted-lgv-split-mem-left-of-mem-comp-of-rank-lt", "mem left of mem comp of rank lt", "mem_left_of_mem_comp_of_rank_lt", "Above the joining vertex, every vertex of a composite path belongs to its left part.", DescribeRole.Theorem),
            Node("weighted-lgv-split-pathsplit", "PathSplit", "PathSplit", "A decomposition of p at a specified vertex x.", DescribeRole.Definition),
            Node("weighted-lgv-split-splitatvertex", "splitAtVertex", "splitAtVertex", "A path split exists at every visited vertex.", DescribeRole.Definition),
            Node("weighted-lgv-split-splitatvertex-comp", "splitAtVertex comp", "splitAtVertex_comp", "Source-equivalent theorem splitAtVertex_comp, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-split-pathsplit-unique", "pathSplit unique", "pathSplit_unique", "Source-equivalent theorem pathSplit_unique, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-split-pathsplit-ext", "PathSplit.ext", "PathSplit.ext", "Any two bundled splits of a ranked path at the same vertex are equal.", DescribeRole.Theorem),
            Node("weighted-lgv-split-splitatvertex-eq", "splitAtVertex eq", "splitAtVertex_eq", "The canonical split agrees with any displayed decomposition at x.", DescribeRole.Theorem),
            Node("weighted-lgv-split-splitatvertex-eq-of-comp", "splitAtVertex eq of comp", "splitAtVertex_eq_of_comp", "Source-equivalent theorem splitAtVertex_eq_of_comp, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-split-swapfirstat", "swapFirstAt", "swapFirstAt", "The first path obtained by exchanging the tails of p and q at x.", DescribeRole.Definition),
            Node("weighted-lgv-split-swapsecondat", "swapSecondAt", "swapSecondAt", "The second path obtained by exchanging the tails of p and q at x.", DescribeRole.Definition),
            Node("weighted-lgv-split-mem-swapfirstat-vertices", "mem swapFirstAt vertices", "mem_swapFirstAt_vertices", "Source-equivalent theorem mem_swapFirstAt_vertices, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-split-mem-swapsecondat-vertices", "mem swapSecondAt vertices", "mem_swapSecondAt_vertices", "Source-equivalent theorem mem_swapSecondAt_vertices, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-split-swapfirstat-twice", "swapFirstAt twice", "swapFirstAt_twice", "Swapping the same two paths twice at the same vertex restores the first path.", DescribeRole.Theorem),
            Node("weighted-lgv-split-swapsecondat-twice", "swapSecondAt twice", "swapSecondAt_twice", "Swapping the same two paths twice at the same vertex restores the second path.", DescribeRole.Theorem),
            Node("weighted-lgv-split-mem-original-first-of-mem-swapfirstat-of-rank-lt", "mem original first of mem swapFirstAt of rank lt", "mem_original_first_of_mem_swapFirstAt_of_rank_lt", "A vertex above the swap vertex in the first swapped path was already in the first original path.", DescribeRole.Theorem),
            Node("weighted-lgv-split-mem-original-second-of-mem-swapsecondat-of-rank-lt", "mem original second of mem swapSecondAt of rank lt", "mem_original_second_of_mem_swapSecondAt_of_rank_lt", "A vertex above the swap vertex in the second swapped path was already in the second original path.", DescribeRole.Theorem),
            Node("weighted-lgv-split-weight-swapfirstat-mul-weight-swapsecondat", "weight swapFirstAt mul weight swapSecondAt", "weight_swapFirstAt_mul_weight_swapSecondAt", "Tail swapping preserves the product of the two path weights.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
