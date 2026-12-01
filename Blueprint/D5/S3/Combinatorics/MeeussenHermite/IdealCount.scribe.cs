using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeeussenHermite;

internal sealed class IdealCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeeussenHermite/IdealCount.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/govindarajan2012higher");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A multiset of labelled axes is its coordinatewise multiplicity vector. Removing the base and splitting by the forced skeleton gives an exact finite count.",
        H("Finite labelled Ferrers ideals"),
        Blocks(
            Node("idealcount-isextraideal", "Extra ideal", "IsExtraIdeal",
                "A finite set of multiset nodes of degree at least two contains every submultiset of degree at least two of each of its nodes. Degree is multiset cardinality.", DescribeRole.Definition),
            Node("idealcount-skeleton", "Forced skeleton", "skeleton",
                "The subset of extra nodes lying below some node of degree at least three.", DescribeRole.Definition),
            Node("idealcount-isskeleton", "Closed forced part", "IsSkeleton",
                "An extra ideal equal to its own skeleton.", DescribeRole.Definition),
            Node("idealcount-mem-skeleton", "Skeleton membership", "mem_skeleton",
                "A node belongs to the skeleton exactly when it belongs to the ideal and lies below a member of degree at least three.", DescribeRole.Theorem),
            Node("idealcount-quadratics", "Quadratic nodes", "quadratics",
                "All multisets of degree two on the labelled axes, including repeated axes.", DescribeRole.Definition),
            Node("idealcount-mem-quadratics", "Degree-two membership", "mem_quadratics",
                "Membership of the full quadratic set is equivalent to degree two.", DescribeRole.Theorem),
            Node("idealcount-card-quadratics", "Number of quadratic nodes", "card_quadratics",
                "The full quadratic set on r axes has cardinality choose(r+1,2), by the second symmetric power count.", DescribeRole.Theorem),
            Node("idealcount-skeletonfiberequiv", "Forced and free decomposition", "skeletonFiberEquiv",
                "For fixed skeleton K of size at most m, remove K from the ideal to obtain an arbitrary subset of the remaining quadratic nodes with m minus |K| members. The inverse adjoins that subset to K.", DescribeRole.Definition),
            Node("idealcount-skeletonfiber-card", "Exact fiber count", "skeletonFiber_card",
                "The fiber has cardinality choose(|quadratics minus K|, m minus |K|). The bijection retains every coordinate labelling and includes the zero-binomial cases.", DescribeRole.Theorem),
            Node("idealcount-base", "Origin and unit vectors", "base",
                "The base has the empty multiset and each singleton multiset of a labelled axis.", DescribeRole.Definition),
            Node("idealcount-fullidealequiv", "Removal of the base", "fullIdealEquiv",
                "Lower ideals containing the base correspond to extra ideals by removal and restoration of the base.", DescribeRole.Definition),
            Node("idealcount-nodeorderiso", "Coordinatewise order isomorphism", "nodeOrderIso",
                "The multiplicity function sends multiset inclusion to coordinatewise order on natural-valued vectors, with finite-support inverse on a finite axis set.", DescribeRole.Definition),
            Node("idealcount-nodeorderiso-degree", "Degree of a vector", "nodeOrderIso_degree",
                "The sum of the coordinates of the multiplicity vector equals the cardinality of its multiset.", DescribeRole.Theorem),
            Node("idealcount-islabelledideal", "Literal Ferrers ideal", "IsLabelledIdeal",
                "A finite coordinatewise lower set in N^r containing all degree-zero and degree-one vectors and having exactly m members of degree at least two.", DescribeRole.Definition),
            Node("idealcount-coordinateidealequiv", "Coordinate and multiset ideals", "coordinateIdealEquiv",
                "Transport along the multiplicity order isomorphism and remove the base to obtain the equivalent extra ideal.", DescribeRole.Definition),
            Node("idealcount-idealcount", "A-triangle count", "idealCount",
                "A_m(r) is the cardinality of the type of finite labelled coordinatewise lower ideals containing the base and having m extras. This is the source A-triangle entry a_(m+r+1,r).", DescribeRole.Definition),
            Node("idealcount-degree-bound", "Bound on degree", "degree_bound",
                "A node of degree d in an extra ideal forces the distinct prefixes of lengths 2 through d, so d is at most the number of extras plus one.", DescribeRole.Theorem),
            Node("idealcount-boundednodes", "Finite set of bounded nodes", "boundedNodes",
                "All multisets of degree at most m+1 form a finite set via the finite symmetric powers on the labelled axes.", DescribeRole.Definition),
            Node("idealcount-finite-idealcount", "Finiteness of the actual count", "finite_idealCount",
                "Every coordinatewise ideal of the specified size lies in the finite family obtained from subsets of the degree bound.", DescribeRole.Theorem),
            Node("idealcount-skeletons", "Finite skeleton family", "skeletons",
                "All skeletons of size at most m, enumerated within the finite degree bound.", DescribeRole.Definition),
            Node("idealcount-mem-skeletons", "Exact enumeration domain", "mem_skeletons",
                "Membership of the skeleton family is equivalent to being a skeleton of size at most m.", DescribeRole.Theorem),
            Node("idealcount-idealcount-sum", "Count over skeleton fibers", "idealCount_sum",
                "Sum the binomial counts of the free quadratic subsets over every possible labelled skeleton. The fibers form a disjoint partition of the actual finite ideals.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
