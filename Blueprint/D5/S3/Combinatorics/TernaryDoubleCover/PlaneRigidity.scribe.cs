using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TernaryDoubleCover;

internal sealed class PlaneRigidityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/white2026doublecovers");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Crossing rigidity on coordinate planes",
        H("Crossing rigidity on coordinate planes"),
        Blocks(
            Node("Side", "Encoded side",
                "A Boolean distinguishes singleton sides from two-element sides. In the latter case the color is the omitted color.", DescribeRole.Definition),
            Node("sng", "Singleton encoding",
                "The constructor encodes the side containing just the selected color.", DescribeRole.Definition),
            Node("prm", "Pair encoding",
                "The constructor encodes the two-element side omitting the selected color.", DescribeRole.Definition),
            Node("memb", "Encoded membership",
                "A color belongs to a singleton if it equals the selected color and to a pair if it differs from the omitted color.", DescribeRole.Definition),
            Node("IsExactDC", "Exact planar multiplicities",
                "The sum of the box multiplicities containing each point of the ternary square is two.", DescribeRole.Definition),
            Node("rowPairOnly", "Pair-only row",
                "On the selected row all three two-element horizontal traces occur with multiplicity one, and each singleton trace has multiplicity zero.", DescribeRole.Definition),
            Node("colPairOnly", "Pair-only column",
                "On the selected column all three two-element vertical traces occur with multiplicity one, and each singleton trace has multiplicity zero.", DescribeRole.Definition),
            Node("Rcount", "Row count",
                "Count the pair-only rows.", DescribeRole.Definition),
            Node("Scount", "Column count",
                "Count the pair-only columns.", DescribeRole.Definition),
            Node("Acount", "Singleton traces",
                "Sum the multiplicities of the boxes with two singleton sides.", DescribeRole.Definition),
            Node("lemmaC", "White's crossing inequality",
                "For any exact planar double cover, the product of the pair-only row and column counts is at most twice the number of singleton boxes, with multiplicities.", DescribeRole.Theorem),
            Node("pick", "Color representative",
                "Choose a color from a nonempty finite set, with default two for the empty set.", DescribeRole.Definition),
            Node("sideCode", "Code a side",
                "Encode a singleton by its unique color and a pair by its omitted color.", DescribeRole.Definition),
            Node("memb_sideCode", "Membership preserved",
                "For a nonempty proper side its encoding gives exactly its original color membership.", DescribeRole.Theorem),
            Node("plug", "Point in a coordinate plane",
                "Change a baseline six-dimensional point at coordinate i to x, then at coordinate j to y.", DescribeRole.Definition),
            Node("plug_apply_left", "First varying coordinate",
                "When the varying coordinates differ, the point has first varying color x.", DescribeRole.Theorem),
            Node("plug_apply_right", "Second varying coordinate",
                "When the varying coordinates differ, the point has second varying color y.", DescribeRole.Theorem),
            Node("plug_apply_other", "Fixed coordinates",
                "Outside both varying coordinates the point agrees with the baseline.", DescribeRole.Theorem),
            Node("traceM", "Plane trace multiplicities",
                "Count the box occurrences with each pair of side codes whose fixed-coordinate sides contain the baseline.", DescribeRole.Definition),
            Node("traceM_isExactDC", "Exact plane restriction",
                "Restricting an exact double cover to a plane with distinct varying axes gives an exact planar double cover.", DescribeRole.Theorem),
            Node("axisPairs", "Axis pairs",
                "Select pairs of axes i and j with i less than j.", DescribeRole.Definition),
            Node("planeSection", "Baseline section",
                "Choose exactly the baselines that are zero at the two varying axes.", DescribeRole.Definition),
            Node("card_lt_pairs", "Ordered representatives of axis pairs",
                "The number of pairs of elements of a finite set of axes with first axis less than second is its cardinality choose two.", DescribeRole.Theorem),
            Node("plane_count", "Total planar singleton traces",
                "For every indexed box family, the sum of the singleton-trace counts over all coordinate planes equals the sum of (6 minus k) choose two times 2 to the power k over its boxes.", DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/TernaryDoubleCover/BoxModel"))]));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("plane-rigidity-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(prose))), role);
}
