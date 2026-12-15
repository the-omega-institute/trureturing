using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DaillyReconstruction;

internal sealed class LiteralSumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/daillylehtila2025subgraphcompositions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On the Dailly family the full multiset determines all labels, while the printed single "
            + "aggregate admits a binary collision between nonisomorphic labelings.",
        H("The Full Composition Multiset and the Printed Aggregate"),
        Blocks(
            Paragraph(Text("Definition 1 of Dailly and Lehtilä gives the full composition multiset M(G), the individual "
                + "vectors S_t(G), and their single sum S(G). Definition 2 uses M(G) for ordinary "
                + "reconstructability and the printed S(G) for sum-reconstructability. A composition's size is "
                + "the sum of its symbol counts, so M(G) yields every S_t(G) by size filtering and coordinatewise "
                + "addition.")),
            Node("printed-sum", "The single printed sum", "printedSumComposition",
                "For a finite vertex type, graph G, labeling f and symbol a, add the a-coordinate of every "
                + "query S_t for t from 1 through |V(G)|.", DescribeRole.Definition),
            Node("single-symbol", "A binary labeling with one A", "singleA",
                "The distinguished vertex r is labeled true, representing A. Every other vertex is labeled "
                + "false, representing B.", DescribeRole.Definition),
            Node("through-vertex", "Connected induced sets through a vertex", "connectedThrough",
                "Filter all finite vertex sets by containment of r and connectedness of the induced graph.", DescribeRole.Definition),
            Node("single-symbol-total", "The single-symbol count is rooted incidence", "printedSumComposition_singleA_eq_card",
                "For any simple graph on a finite vertex type and any vertex r, the A-coordinate of the printed "
                + "sum for singleA(r) is the cardinality of connectedThrough(G,r). Each such set has one copy of "
                + "A.", DescribeRole.Theorem),
            Node("query-transport", "Order queries under isomorphism", "sumComposition_iso",
                "For finite simple graphs G and H, an isomorphism e from G to H, a labeling f of G into any "
                + "symbol type, every natural order and every symbol, the source query equals the target query "
                + "for f composed with e inverse. The isomorphism carries induced connected vertex sets "
                + "bijectively and preserves their sizes and transported symbol counts.", DescribeRole.Theorem),
            Node("full-multiset", "The composition multiset", "compositionMultiset",
                "For any finite vertex type and any symbol type, take the multiset of symbol-count functions "
                + "obtained from the connected induced vertex sets. A composition occurs with its full "
                + "multiplicity.", DescribeRole.Definition),
            Node("recover-queries", "Recovering each order query", "sumComposition_eq_of_compositionMultiset_eq",
                "For a finite graph and finite alphabet, equality of the full composition multisets of two "
                + "labelings implies equality of each natural-order query at every symbol. Filtering by the sum "
                + "of the symbol counts selects precisely the sets of that order.", DescribeRole.Theorem),
            Node("ordinary-reconstruction", "Ordinary reconstruction for every m", "dailly_compositionMultiset_injective",
                "For every natural m and each finite alphabet, the map from labelings of S_{1,4,20m+7} to their "
                + "full composition multiset is injective. The recovered order queries invoke size-indexed "
                + "reconstruction, giving equality on the fixed vertex set and hence a label-preserving identity "
                + "isomorphism.", DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("dailly-lehtila-2025-subdivided-star-reconstruction"),
                    ResolutionKind.Proved)),
            Node("evaluation-at-one", "Total incidence from the rooted polynomial", "eval_one_incidencePolynomial_eq_card",
                "For every finite spider and root r, evaluating its incidence polynomial at 1 gives the "
                + "cardinality of connectedThrough(spider(L),r) as an integer. Each monomial evaluates to one.", DescribeRole.Theorem),
            Node("arm-total", "Rooted total on an arbitrary arm", "printedSumComposition_singleA_arm",
                "For a finite arm index type with decidable equality, place A at index i on arm a. The printed "
                + "A-count is (i.val+1 plus the product of L(b)+1 over b distinct from a) times (L(a)−i.val). The "
                + "two terms count the center-free intervals and the independent prefixes of the "
                + "center-containing sets.", DescribeRole.Theorem),
            Node("long-arm-total", "The long-arm A-count", "dailly_printedSumComposition_singleA",
                "For every natural m, put ℓ=20m+7. At every distance p with 1 ≤ p ≤ ℓ on the long arm, the "
                + "A-coordinate of the printed aggregate for a single A there is (p+10)(ℓ−p+1). The factor 10 is "
                + "the product of the two shorter arms' prefix counts.", DescribeRole.Theorem),
            Node("collision", "Two positions yield the same printed vector", "dailly_literal_collision",
                "For every natural m with m ≥ 1, put A at distance 1 in one labeling and at distance ℓ−10 in "
                + "the other. Both A-counts are 11ℓ, and both B-counts agree because the sum of the two "
                + "coordinates counts all vertex incidences. The two printed vectors are equal.", DescribeRole.Theorem),
            Node("no-label-isomorphism", "The colliding labelings are nonisomorphic", "dailly_literal_no_label_iso",
                "For every natural m with m ≥ 1, there is no automorphism e of the same spider for which the "
                + "first witness label at every v equals the second witness label at e(v). Transport would equate "
                + "all size queries, so their injectivity would equate the labelings. But their unique A-vertices "
                + "have distinct arm indices 0 and ℓ−11. Equivalently, the distinct distances from the unique "
                + "trivalent center exclude a label-preserving automorphism.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) => Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create(Owner + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role, resolution);
}
