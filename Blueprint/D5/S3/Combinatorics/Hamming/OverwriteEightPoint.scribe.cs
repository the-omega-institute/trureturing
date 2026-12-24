using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming;

internal sealed class OverwriteEightPointDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Hamming/OverwriteEightPoint.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Count distinct opposite-overwrite output rectangles by ordered parallel directed edge pairs and determine their sharp eight-point bound.",
        H("Directed Overwrite Rectangles in an Eight-Point Set"),
        Blocks(
            Paragraph(Text("Fix two words d and x in a product of possibly different coordinate alphabets. They may differ only on a subset of the axes. A rectangle consists of four labeled outputs of opposite compositions of two coordinate overwrite operations, evaluated at d and x. Its four vertices must be distinct. When counting rectangles in a finite set E, two operation pairs with identical four labeled outputs are counted only once.")),
            Entry("overwrite-eight-replace", "replace", "Coordinate replacement",
                "Copy the coordinates of the prescribed word into the selected positions and retain the remaining positions of the original word."),
            Entry("overwrite-eight-agrees", "agrees", "Agreement on a support",
                "Every coordinate of the selected support agrees with the prescribed word."),
            Entry("overwrite-eight-edges", "edges", "Directed edge sources",
                "A source belongs to E, agrees with d on the support, and remains in E after replacing the support by x. For a nonempty support of differing coordinates, the target is distinct from the source."),
            Entry("overwrite-eight-k", "k", "Direction edge count",
                "The number of source vertices of the directed edges in the support."),
            Theorem("overwrite-eight-matching", "edge_matching_bound", "Disjoint endpoint bound",
                "On a nonempty support of differing coordinates, twice the edge count is at most the cardinality of E.",
                "Replacement is injective on words agreeing with d on the support, because all overwritten coordinates already have prescribed values. Every target agrees with x there, so the source and target sets are disjoint. Both sets lie in E."),
            Theorem("overwrite-eight-partial", "partial_overlap_empty", "Partial overlap with a saturated support",
                "If a nonempty support s of differing coordinates has twice its edge count equal to the cardinality of E, then the edge count for any support t that meets s without containing s is zero.",
                "Saturation partitions E into lower and upper endpoints, which on s agree either entirely with d or entirely with x. A t-edge touching a coordinate of s must move from lower to upper. If it leaves another coordinate of s unchanged, it cannot be such an edge."),
            Theorem("overwrite-eight-double", "disjoint_edge_double", "Transport across a saturated support",
                "If the support s is saturated as above and t is disjoint from s, the t-edge count is twice the count for the union of s and t.",
                "Every point can be moved to its partner obtained by replacing the coordinates of s. In the set of t-edge sources, the lower s-part is exactly the source set for the union support. The upper part is its bijective image under s-replacement because disjoint replacements commute. The two parts are disjoint."),
            Entry("overwrite-eight-active", "active", "Differing input coordinates",
                "The finite set of indices at which d and x have unequal coordinates."),
            Entry("overwrite-eight-directions", "directions", "Valid displacement supports",
                "All nonempty subsets of the differing input coordinates."),
            Entry("overwrite-eight-rectangles", "Rectangles", "Realizable labeled rectangles",
                "The type of injective four-output functions with vertices in E that equal the outputs of opposite compositions of coordinate overwrites at d and x."),
            Entry("overwrite-eight-equivalence", "rectangleEquiv", "Equivalent edge-pair description",
                "A realizable rectangle is in bijection with a valid support and an ordered pair of distinct directed edge sources for that support. To construct a rectangle from two edge sources, both operations retain the support and write the corresponding edge-source coordinate on the complement. The two distinct edge sources give different written values on at least one complementary coordinate. Conversely, the frozen separation criterion implies a nonempty support of active jointly retained coordinates. The two outputs at d give the sources and the outputs at x replace precisely that support. The output function determines both sources and the support."),
            Theorem("overwrite-eight-card", "card_rectangles", "Exact distinct-rectangle count",
                "For any finite axis type, sum k(s)·(k(s)−1) over the valid supports s to obtain the cardinality of the realizable labeled rectangles.",
                "Use the edge-pair equivalence and the cardinality of a dependent sum. A set of k edges has k(k−1) ordered distinct edge pairs."),
            Entry("overwrite-eight-bound", "eightBound", "Distance-dependent upper limit",
                "For input Hamming distances zero, one, two and three, the bounds are 0, 12, 26 and 42 respectively. Only those distances are claimed."),
            Theorem("overwrite-eight-upper", "card_rectangles_le_eight", "Eight-point upper bound",
                "For any finite axis type, the number of realizable rectangles in a set of at most eight points is at most the distance-dependent bound when the two initial words differ at no more than three coordinates. Extra agreeing axes are permitted.",
                "Each direction contributes at most twelve. If no direction attains four edges, every direction contributes at most six and the number of nonempty supports is two to the Hamming distance minus one. Otherwise a direction s with four edges saturates E. Partial overlaps contribute zero. Each nonempty support t disjoint from s can be grouped with its union with s, whose edge count is half as large. Each such pair contributes at most fourteen. At most two active axes remain. If there are two, their joint support contributes at most two unless it too saturates E. In that case the two singleton directions are excluded by its saturation. Together with the saturated support itself, these cases give the stated bounds."),
            Theorem("overwrite-eight-attainment", "card_rectangles_eight_attained", "All four bounds are attained",
                "For every three-element axis type and nontrivial coordinate alphabets, and every pair of prescribed inputs, there is a set E of exactly eight points reaching the corresponding bound.",
                "For each axis choose a two-value subset containing both input values when they differ, and choose a second value when they agree. Their full product has eight points. For any valid support s its directed edge count is two raised to three minus the cardinality of s. Sum the ordered-distinct-pair counts by support size."))));

    private static DocumentBlock Entry(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
