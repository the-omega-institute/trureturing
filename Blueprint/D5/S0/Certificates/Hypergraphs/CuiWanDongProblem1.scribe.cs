using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Hypergraphs;

internal sealed class CuiWanDongProblem1Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cui2026dpcolorversus");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An expanded theta hypergraph has Berge girth four and its DP and ordinary coloring counts agree for every k ≥ 2.",
        H("A counterexample to Cui–Wan–Dong Problem 1"),
        Blocks(
            Describe.Lean(DescribeId.Create("cui-wan-dong-problem-1-claim"),
                DeclarationHandle.Create(Prefix + "problem1Claim"),
                H("The published universal assertion"), StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Problem 1 on p. 2 asks whether every finite simple hypergraph of attained even girth has strictly fewer DP colorings than ordinary proper colorings at every integer k at or above a positive threshold N. "
                        + "The Lean claim quantifies over vertex and edge-index types V and E with instances Finite V, Finite E and Nonempty V, each hypergraph H on those types, and every natural g. "
                        + "The edge map E → Finset V is injective and every edge has at least two vertices. "
                        + "The girth premise requires a Berge cycle of length g and requires g to be at most the length of every Berge cycle. "
                        + "When g is even, the claim asks for a natural N > 0 followed by the strict inequality for every natural k ≥ N. "
                        + "Since N is positive, this quantifies over exactly the integers k ≥ N in the source.")),
                    Paragraph(Text(
                        "The edge-domain reading of the printed cover definition takes the family of forbidden-map domains to be a subset of the edge set. "
                        + "The edge-deletion rule and the natural cover in §2.2 use these domains. "
                        + "The Berge-cycle convention requires at least two steps. At length one, the printed cyclic incidence condition alone admits a singleton incident vertex and edge. "
                        + "The displayed formal assertion uses the edge-domain and Berge-cycle readings throughout."))),
                DescribeRole.Definition),
            PaperDefinitions(),
            GirthDefinitions(),
            Describe.Lean(DescribeId.Create("cui-wan-dong-problem-1-girth"),
                DeclarationHandle.Create(Prefix + "expandedTheta_girth_four"),
                H("Girth of the expanded theta"), StatementSource.FromAuthor(GirthFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The length-four witness goes through s, u, t, v and back to s. "
                    + "The finite incidence checks show that two distinct edges cannot share two vertices and that three distinct edges cannot meet in three distinct cyclic intersection vertices. "
                    + "This excludes lengths two and three, which are all the permitted lengths below four. "
                    + "A private leaf belongs to just one edge and cannot be a cycle vertex."))),
                DescribeRole.Theorem),
            CountingDefinitions(),
            Describe.Lean(DescribeId.Create("cui-wan-dong-problem-1-count"),
                DeclarationHandle.Create(Prefix + "expandedTheta_dp_eq_proper"),
                H("The natural cover minimizes the count"), StatementSource.FromAuthor(CountFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "On each edge, fix an anchor coordinate. The forbidden tuples give bijections between the occupied anchor colors and the occupied colors at each coordinate. "
                        + "Extend these by bijections of the complements to obtain a perfect matching. "
                        + "The extension contains every original forbidden tuple, so the allowed count can only decrease.")),
                    Paragraph(Text(
                        "For each fixed starting color and actual terminal color y, the two short paths have extension counts a+δ(u,y) and a+δ(v,y), with a=k³−2k. "
                        + "For each triple, summing over its private leaf gives k minus an equality indicator on the core colors. Summing the two triple factors over the internal color gives the short-path count. "
                        + "For the three binary edges, relabel along the path by the matched-color permutations and count the exclusions at the two internal vertices. "
                        + "The long path contributes b−δ(w,y), with b=k²−3k+3. "
                        + "Here u, v and w are the images of the starting color under the respective path permutations, and δ is the equality indicator.")),
                    Paragraph(Text(
                        "The disjoint interiors give a product. Summing over y gives b(ka²+2a+δ(u,v))−(a+δ(u,w))(a+δ(v,w)). "
                        + "Relative to coincidence of all three targets, the row differences are 0 when all coincide, 2a+1 when the short targets alone coincide, "
                        + "a+1−b when the long target coincides with exactly one short target, and 2a+1−b when all are distinct. "
                        + "For k ≥ 2, a ≥ 0 and b ≤ a+1 make all four differences nonnegative. "
                        + "The identity transports of the natural cover attain coincidence for every starting color.")),
                    Paragraph(Text(
                        "The vertex and edge bijections identify all seven supports with the supports of the indexed hypergraph. "
                        + "Together with the one-based to zero-based palette equivalence, they give cover and coloring bijections preserving allowance. "
                        + "The natural covers correspond, and their allowed colorings are exactly the proper colorings. The minimum over all covers is attained there."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cui-wan-dong-problem-1-refutation"),
                DeclarationHandle.Create(Prefix + "problem1_refutation"),
                H("Refutation of Problem 1"), StatementSource.FromAuthor(Disp(new Formula.Not(V("problem1Claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Apply the universal assertion to the ten-vertex expanded theta, its seven edges and attained even girth four. "
                        + "For any positive threshold N it gives, choose k=max(N,2). "
                        + "The equality at this k contradicts strict inequality.")),
                    Paragraph(Text(
                        "The witness has four size-three edges and three size-two edges, placing it outside the uniform case of Theorem 6. "
                        + "The finite incidence certificate concerns this hypergraph. The count comparison holds for every natural k ≥ 2."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cui-wan-dong-2026-problem-1"), ResolutionKind.Refuted))),
        []));

    private static DocumentBlock PaperDefinitions() => new DocumentBlock.Section(
        H("Hypergraphs and the paper's coloring counts"), Blocks(
            LiteratureDefinition("simple-hypergraph", "Hypergraph", "Simple hypergraph",
                "CuiWanDong.Hypergraph V E gives an edge map E → Finset V, a proof of injectivity, and a proof that every support has cardinality at least two. The claim supplies the finite vertex and edge instances and the nonempty vertex instance."),
            LiteratureDefinition("paper-palette", "PaperColor", "One-based palette",
                "CuiWanDong.PaperColor k is the subtype of natural labels i with 1 ≤ i ≤ k."),
            LiteratureDefinition("edge-matching", "EdgeMatching", "Forbidden maps on an edge",
                "CuiWanDong.EdgeMatching S k is a finite set of maps from the vertices of the edge support S to the one-based palette. If two forbidden maps agree at any vertex of S, the maps coincide. This is pairwise disjointness of the graphs on the common domain."),
            Paragraph(Text(
                "CuiWanDong.Hypergraph.Cover H k assigns an edge matching to each indexed support. "
                + "CuiWanDong.Hypergraph.Allowed says that the restriction of the coloring to every edge lies outside that edge's forbidden set. "
                + "CuiWanDong.Hypergraph.Proper says that every edge contains two vertices of different colors.")),
            Paragraph(Text(
                "For H, CuiWanDong.Hypergraph.properCard H k counts proper vertex colorings and CuiWanDong.Hypergraph.coverCard H M counts colorings allowed by the given cover M. "
                + "CuiWanDong.Hypergraph.dpCard H k is the infimum in the naturals of the range of cover counts. In the finite setting it is the minimum, with the natural cover supplying a cover.")),
            LiteratureDefinition("paper-natural-cover", "naturalCover", "Natural cover",
                "CuiWanDong.Hypergraph.naturalCover forbids every constant map on each edge, using one forbidden map per palette color on the nonempty support.")));

    private static DocumentBlock GirthDefinitions() => new DocumentBlock.Section(
        H("Berge cycles and the indexed witness"), Blocks(
            RepoDefinition("cyclic-successor", "cyclicSucc", "Cyclic successor",
                "DPGirth.cyclicSucc on Fin n advances i to (i+1) modulo n."),
            LiteratureDefinition("cycle-data", "CycleData", "Cyclic incidence data",
                "DPGirth.CycleData takes an edge map and a natural length n. It gives injective maps for the vertex and edge-index lists from Fin n. The support at each edge index contains the vertex at that position and the vertex at its cyclic successor. Injectivity of the edge map turns distinct indices into distinct edges."),
            LiteratureDefinition("berge-cycle", "HasBergeCycle", "Berge cycle",
                "DPGirth.HasBergeCycle for an edge map and natural n requires 2 ≤ n and a nonempty type of cyclic incidence data of length n."),
            LiteratureDefinition("attained-berge-girth", "HasBergeGirth", "Attained Berge girth",
                "DPGirth.HasBergeGirth for an edge map and natural g requires a Berge cycle of length g and requires g ≤ n for every natural n that is a Berge-cycle length."),
            Paragraph(Text(
                "DPGirth.Vertex is Fin 10 and DPGirth.Edge is Fin 7. "
                + "In vertex order s, t, u, v, w, z and leaves ua, ub, va, vb, the map DPGirth.edge assigns the following supports to indices 0 through 6 in order. "
                + "They are {0,2,6}, {2,1,7}, {0,3,8}, {3,1,9}, {0,4}, {4,5}, and {5,1}.")),
            RepoDefinition("expanded-theta", "expandedTheta", "Expanded theta hypergraph",
                "CuiWanDong.expandedTheta uses those ten vertices and seven injectively indexed supports, each of size at least two. The paths are s–u–t, s–v–t and s–w–z–t, with a distinct private leaf added to each edge of the two short paths."),
            RepoDefinition("four-cycle-data", "fourCycle", "The four-cycle certificate",
                "DPGirth.fourCycle gives vertex indices 0, 2, 1, 3 and edge indices 0, 1, 3, 2, with both injectivity conditions and the two incidences at each step.")));

    private static DocumentBlock CountingDefinitions() => new DocumentBlock.Section(
        H("Counting with ordered edge coordinates"), Blocks(
            Paragraph(Text(
                "DPCount.Vertex has the ten named vertices and DPCount.Edge has the seven named edges su, ut, sv, vt, sw, wz and zt. "
                + "Their Fintype instances enumerate these constructors and their derived equality instances decide equality of constructors.")),
            RepoDefinition("edge-arity", "arity", "Edge arity",
                "DPCount.Edge.arity is three on su, ut, sv and vt, and two on sw, wz and zt."),
            RepoDefinition("edge-coordinate", "vertex", "Vertex at an edge coordinate",
                "DPCount.Edge.vertex maps each ordered slot to its vertex. Endpoints occur in path order from s toward t, followed on each triple by its private leaf."),
            Paragraph(Text(
                "DPCount.Edge.vertices is the image of all slots under the slot-to-vertex map. "
                + "DPCount.Edge.slotEquiv makes this map a bijection from the slots to the subtype of vertices in that support.")),
            RepoDefinition("coordinate-palette", "Color", "Zero-based palette",
                "DPCount.Color k is Fin k. Subtracting one identifies the paper's labels 1 through k with these colors."),
            RepoDefinition("coordinate-coloring", "Coloring", "Vertex coloring",
                "DPCount.Coloring k assigns a zero-based color to each named vertex."),
            RepoDefinition("coordinate-matching", "Matching", "Forbidden tuples on slots",
                "DPCount.Matching k n is a finite family of color tuples on Fin n. Any two tuples in the family agreeing at a slot coincide."),
            RepoDefinition("perfect-matching", "PerfectMatching", "Perfect matching of colors",
                "DPCount.PerfectMatching k n assigns a permutation of Fin k to each slot in Fin n. A common color index picks one tuple by evaluating each permutation at that index."),
            RepoDefinition("matching-of-permutations", "toMatching", "Forbidden set of a perfect matching",
                "DPCount.PerfectMatching.toMatching takes the image of all common color indices under the tuple map. The permutation at each slot gives the disjointness condition."),
            RepoDefinition("fits-perfect-matching", "Fits", "A forbidden perfect-matching tuple",
                "DPCount.Fits holds if a single common color index generates the given tuple at every slot."),
            Paragraph(Text(
                "DPCount.Cover k assigns a matching to each named edge on its slots. "
                + "DPCount.Allowed requires that each edge restriction avoids the corresponding finite set of forbidden tuples. "
                + "DPCount.Proper requires two vertices of different colors in every distinct edge support.")),
            RepoDefinition("perfect-cover", "PerfectCover", "Perfect cover",
                "DPCount.PerfectCover k assigns a perfect matching of the corresponding arity to every named edge."),
            RepoDefinition("perfect-allowed", "PerfectAllowed", "Allowed coloring of a perfect cover",
                "DPCount.PerfectAllowed requires every edge tuple to fail the Fits condition for its perfect matching."),
            RepoDefinition("identity-cover", "natural", "Identity perfect cover",
                "DPCount.natural uses the identity permutation at every slot of every edge, so the matching forbids exactly the constant tuples on these nonempty edges."),
            Paragraph(Text(
                "DPCount.coverCard counts the allowed colorings of a given coordinate cover, DPCount.properCard counts proper coordinate colorings, "
                + "and DPCount.dpCard takes the infimum in the naturals of the range of coordinate cover counts.")),
            RepoDefinition("predicate-cardinality", "count", "Integer-valued count",
                "DPCount.count casts the Nat.card of the subtype satisfying a predicate to the integers. Its counting uses here have finite carriers."),
            RepoDefinition("color-indicator", "delta", "Equality indicator",
                "DPCount.delta is the integer one when its two colors coincide and zero otherwise."),
            RepoDefinition("slot-transport", "transport", "Matched color from one slot to another",
                "DPCount.transport for a perfect matching first applies the inverse of the source slot's permutation, then the target slot's permutation."),
            RepoDefinition("short-interior", "ShortInterior", "Short-path interior colors",
                "DPCount.ShortInterior pairs the color of the internal core vertex with the two private leaf colors in path order."),
            RepoDefinition("long-interior", "LongInterior", "Long-path interior colors",
                "DPCount.LongInterior is a pair of colors for the two internal vertices in path order."),
            RepoDefinition("short-path-allowed", "ShortOK", "Allowed short-path assignment",
                "DPCount.ShortOK fixes both endpoint colors and tests the three interior colors. The first triple uses the starting color, middle color and first leaf. The second uses the middle color, terminal color and second leaf. Both tuples must fail Fits."),
            RepoDefinition("short-path-target", "ShortTarget", "Distinguished short-path terminal color",
                "DPCount.ShortTarget transports the starting color from slot zero to slot one of the first triple, then from slot zero to slot one of the second triple."),
            RepoDefinition("long-path-allowed", "LongOK", "Allowed long-path assignment",
                "DPCount.LongOK fixes both endpoint colors, inserts the two interior colors, and requires all three successive pairs to fail Fits on their respective binary edges."),
            RepoDefinition("long-path-target", "LongTarget", "Distinguished long-path terminal color",
                "DPCount.LongTarget composes the transports from slot zero to slot one of the three binary edges in path order."),
            RepoDefinition("short-path-base", "shortBase", "Short-path count term",
                "DPCount.shortBase is the integer k³−2k, before adding the terminal equality indicator."),
            RepoDefinition("long-path-base", "longBase", "Long-path count term",
                "DPCount.longBase is the integer k²−3k+3, before subtracting the terminal equality indicator."),
            RepoDefinition("path-row-count", "row", "Sum over the terminal color",
                "DPCount.row for three distinguished colors u, v and w sums (a+δ(u,y))(a+δ(v,y))(b−δ(w,y)) over all terminal colors y in Fin k."),
            RepoDefinition("path-assignments", "Assignments", "Color assignments by path",
                "DPCount.Assignments stores the colors at s and t followed by the first short interior, the second short interior and the long interior."),
            RepoDefinition("decode-assignment", "decode", "Vertex colors from a path assignment",
                "DPCount.decode reads each vertex's color from the corresponding coordinate of the path assignment."),
            RepoDefinition("assignment-equivalence", "assignmentEquiv", "Path assignment bijection",
                "DPCount.assignmentEquiv uses decode in one direction and reads the vertex colors in path order in the other."),
            RepoDefinition("allowed-assignment", "AssignmentAllowed", "Pathwise allowance",
                "DPCount.AssignmentAllowed requires ShortOK for su–ut and sv–vt, and LongOK for sw–wz–zt, with common colors at s and t.")));

    private static DocumentBlock.Describe LiteratureDefinition(string id, string declaration, string title, string prose) =>
        Definition(id, declaration, title, prose, AssessedProvenance.FromLiterature(Source));

    private static DocumentBlock.Describe RepoDefinition(string id, string declaration, string title, string prose) =>
        Definition(id, declaration, title, prose, AssessedProvenance.FromRepo(Source));

    private static DocumentBlock.Describe Definition(string id, string declaration, string title, string prose,
        AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula V(string s) => FormulaDsl.Id(s);
    private static Formula Fn(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Instance(string name, Formula carrier) =>
        Seq(OpenBracket, Fn(name, carrier), CloseBracket);

    private static Formula ClaimFormula()
    {
        var v = V("V");
        var e = V("E");
        var h = V("H");
        var g = V("g");
        var k = V("k");
        var n = V("N");
        var nat = Seq(Mathbb, Grp(V("N")));
        return Disp(Seq(Forall, Sp, v, Comma, Sp, e, Sp, Colon, Sp, V("Type"), Comma, Sp,
            Instance("Finite", v), Sp, Instance("Finite", e), Sp, Instance("Nonempty", v), Sp,
            Forall, Sp, h, Sp, Colon, Sp, Fn("Hypergraph", v, e), Comma, Sp,
            Forall, Sp, g, Sp, Colon, Sp, nat, Comma, Sp,
            Parenthesized(Seq(Fn("HasBergeGirth", Fn("edge", h), g), Sp, Land, Sp, Fn("Even", g))),
            Sp, Implies, Sp, Exists, Sp, n, Sp, Colon, Sp, nat, Comma, Sp,
            Less(D(0), n), Sp, Land, Sp,
            Parenthesized(Seq(Forall, Sp, k, Sp, Colon, Sp, nat, Comma, Sp, k, Sp, Ge, Sp, n, Sp, Implies, Sp,
                Less(Fn("dpCard", h, k), Fn("properCard", h, k))))));
    }

    private static Formula GirthFormula() =>
        Disp(Fn("HasBergeGirth", Fn("edge", V("expandedTheta")), D(4)));

    private static Formula CountFormula()
    {
        var h = V("expandedTheta");
        var k = V("k");
        return Disp(Seq(Forall, Sp, k, Sp, Colon, Sp, Mathbb, Grp(V("N")), Comma, Sp,
            k, Sp, Ge, Sp, D(2), Sp, Implies, Sp,
            Equal(Fn("dpCard", h, k), Fn("properCard", h, k))));
    }
}
