using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGSparsest24Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum arc count of a connected DDMOG on twenty-four vertices is 36.",
        H("Minimum arc count of a connected DDMOG at order 24"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ddmog-vertex-weight-zero"),
                DeclarationHandle.Create(Prefix + "weight_eq_zero"),
                H("A DDM labeling has weight zero at every vertex"),
                StatementSource.FromAuthor(Disp(WeightZero())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let D be a digraph on a finite vertex type V and let f be a DDM labeling "
                        + "by the integers 1 through the cardinality of V. For a vertex v, weight(D,f,v) "
                        + "is the incoming label sum minus the outgoing label sum. The choice of v "
                        + "supplies a vertex of V. Each arc contributes its endpoint label product "
                        + "with opposite signs to the sum of labeled weights. That sum is zero. "
                        + "Since the label sum is positive and the weight is common to all vertices, "
                        + "the weight at v is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddmog-underlying-adjacency"),
                DeclarationHandle.Create(Prefix + "underlying_adj_iff"),
                H("Underlying adjacency comes from an arc in either direction"),
                StatementSource.FromAuthor(Disp(UnderlyingAdjacency())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let D be a digraph on a vertex type V and assume its arc relation "
                        + "is asymmetric. The simple graph U(D) is Digraph.toSimpleGraphInclusive. "
                        + "For any vertices u and v, an arc in either direction implies that "
                        + "the vertices are distinct by asymmetry. This supplies the distinctness "
                        + "condition for adjacency in U(D)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddmog-positive-degree-at-least-three"),
                DeclarationHandle.Create(Prefix + "three_le_degree"),
                H("A balanced vertex of positive degree has at least three neighbors"),
                StatementSource.FromAuthor(Disp(ThreeNeighbors())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let D be an asymmetric digraph on a finite vertex type V with "
                        + "positive injective integer labels f. At a vertex v of positive underlying "
                        + "degree and weight zero, the incoming and outgoing label sums agree. "
                        + "Both neighbor sets are nonempty and they are disjoint by asymmetry. "
                        + "With one neighbor in each set, equality of sums would give equal labels "
                        + "to distinct vertices. This is the pointwise degree bound used at order 11."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddmog-arc-count-equals-underlying-edge-count"),
                DeclarationHandle.Create(Prefix + "edgeCount_eq_card_edgeFinset"),
                H("An asymmetric digraph has one arc per underlying edge"),
                StatementSource.FromAuthor(Disp(ArcAndEdgeCounts())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For an asymmetric digraph D on a finite vertex type V, send the "
                        + "arc (u,v) to the unordered edge with endpoints u and v in U(D). "
                        + "Asymmetry excludes opposite arcs, giving injectivity. Each underlying "
                        + "edge comes from an arc in one direction, giving surjectivity. "
                        + "Order 11 uses this count equality in the handshaking identity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddmog-arc-bound-and-cubic-equality"),
                DeclarationHandle.Create(Prefix + "three_mul_card_le_two_mul_edgeCount"),
                H("The degree-sum bound and its cubic equality case"),
                StatementSource.FromAuthor(Disp(Bound())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let U(D) be Digraph.toSimpleGraphInclusive. The vertex type V has "
                        + "a Fintype instance. The predicate Asymm applies to the arc relation Adj(D), "
                        + "so it excludes loops and opposite arcs. Each arc then corresponds to one "
                        + "undirected edge of U(D). The labels are integers. IsDDMLabeling requires "
                        + "a bijection onto the integers from 1 through the cardinality of V, and a "
                        + "common vertex weight, computed as incoming minus outgoing label sum. "
                        + "Positive degree is the paper's no-isolated-vertices assumption.")),
                    Paragraph(Text("Multiplying each vertex weight by its label and summing gives zero "
                        + "because each arc contributes its endpoint product once with each sign. "
                        + "At each vertex, the carrier is nonempty and the sum of labels is positive, "
                        + "so the common weight is zero. A positive-degree vertex must have both an "
                        + "in-neighbor and an out-neighbor. If it has degree two, balance gives equal "
                        + "labels to these distinct vertices, contrary to injectivity. "
                        + "Handshaking now gives the inequality. Equality holds precisely when every "
                        + "degree is three, because all degrees are at least three. Summing the degrees "
                        + "of a cubic underlying graph also gives the converse.")),
                    Paragraph(Text("The argument formalizes the degree-sum part of Lemma 3.1, using "
                        + "Definitions 1.1–1.2 and the degree restriction in Lemma 1.3. The equality "
                        + "criterion records the exact equality condition for that part of the bound.")),
                    Paragraph(Text("Mathematical checks of the hypotheses. Without positive degree, "
                        + "the edgeless singleton is asymmetric and label 1 gives a DDM labeling with weight 0. "
                        + "The bound fails because n = 1 and m = 0 give 3 > 0.")),
                    Paragraph(Text("Without the DDM-labeling hypothesis, take the single arc from the "
                        + "vertex labeled 1 to the vertex labeled 2. The relation is asymmetric and "
                        + "both underlying degrees are 1. The weights are −2 and 1, respectively, "
                        + "and n = 2 and m = 1 give 6 > 2.")),
                    Paragraph(Text("Without Asymm, put both opposite arcs between the vertices labeled "
                        + "1 and 2. Both underlying degrees are 1. Each vertex has the same in-neighbor "
                        + "and out-neighbor, so both weights are 0 and the labels give a DDM labeling. "
                        + "The two arcs give n = 2 and m = 2, hence 6 > 4."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddmog-connected-minimum-order-24"),
                DeclarationHandle.Create(Prefix + "connectedArcCounts24_isLeast"),
                H("The connected minimum at order 24 is 36"),
                StatementSource.FromAuthor(Disp(Minimum())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Question 1.15 asks how many arcs a connected minimal sparsity "
                        + "DDMOG has at a given order and at which orders this count differs from MS(n). "
                        + "Definition 1.13 defines MS(n) as the minimum among DDMOGs with no isolated "
                        + "vertices. Theorem 1.14 and Table 2 give MS(24) = 36. The statement here "
                        + "resolves both clauses at order 24. Fin(24) indexes all 24 vertices up to "
                        + "relabeling. Connected means that the undirected graph U(D) is connected.")),
                    Paragraph(Text("Every connected underlying graph on these 24 vertices has "
                        + "positive degree at every vertex. The general degree-sum bound gives "
                        + "72 at most twice the arc count. To attain 36, label the vertex indexed "
                        + "by i with i + 1 for i from 0 through 23. Use these arcs in index coordinates.")),
                    Paragraph(Text("(0,9), (7,0), (7,5), (5,19), (6,7), (6,14), "
                        + "(11,5), (11,14), (14,18), (18,23), (8,2), (8,18), "
                        + "(20,4), (20,11), (4,2), (4,17), (2,13), (16,1), "
                        + "(16,20), (1,0), (1,15), (17,15), (15,19), (19,21), "
                        + "(13,12), (9,13), (10,3), (10,17), (3,23), (12,3), "
                        + "(12,9), (21,8), (21,10), (22,6), (22,16), (23,22).")),
                    Paragraph(Text("The oriented pairs are distinct and have no loops or opposites. "
                        + "The incoming and outgoing label sums agree vertex by vertex. Their common "
                        + "values in index order are 10, 17, 14, 24, 21, 20, 23, 7, 22, 14, 22, 21, "
                        + "14, 13, 19, 20, 23, 16, 24, 22, 17, 20, 24, 23. "
                        + "For connectivity, take root 0. The following underlying edges each join "
                        + "an already reached vertex to a new vertex.")),
                    Paragraph(Text("(0,9), (0,7), (0,1), (9,13), (9,12), (7,5), (7,6), (1,16), "
                        + "(1,15), (13,2), (12,3), (5,19), (5,11), (6,14), (6,22), (16,20), "
                        + "(15,17), (2,8), (2,4), (3,10), (3,23), (19,21), (14,18). "
                        + "These 23 edges reach every vertex. The certificate proves membership "
                        + "of 36 in the set of feasible counts. The lower bound proves leastness."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-ddmog-order-24"),
                    ResolutionKind.Proved)))));

    private static Formula WeightZero()
    {
        var v = F.Id("V");
        var graph = F.Id("D");
        var labeling = F.Id("f");
        var conclusion = All("v", v, Equal(Call("weight", graph, labeling, F.Id("v")), D(0)));
        var hypotheses = Implies(Call("IsDDMLabeling", graph, labeling), conclusion);
        return All("V", F.Id("Type"),
            Seq(OpenBracket, Call("Fintype", v), CloseBracket, Sp,
                All("D", Call("Digraph", v),
                    All("f", new Formula.TypeArrow(v, F.Id("Int")), hypotheses))));
    }

    private static Formula UnderlyingAdjacency()
    {
        var v = F.Id("V");
        var graph = F.Id("D");
        var left = F.Id("u");
        var right = F.Id("v");
        var arc = Call("Adj", graph, left, right);
        var reverseArc = Call("Adj", graph, right, left);
        var eitherArc = new Formula.Logic(arc, FormulaLogicOperator.Or, reverseArc);
        var adjacency = Call("Adj", Call("U", graph), left, right);
        return All("V", F.Id("Type"), All("D", Call("Digraph", v),
            Implies(Call("Asymm", Call("Adj", graph)),
                All("u", v, All("v", v, Equivalent(adjacency, eitherArc))))));
    }

    private static Formula ThreeNeighbors()
    {
        var carrier = F.Id("V");
        var graph = F.Id("D");
        var labeling = F.Id("f");
        var vertex = F.Id("v");
        var degree = Call("degree", Call("U", graph), vertex);
        var result = All("v", carrier, Implies(Less(D(0), degree),
            Implies(Equal(Call("weight", graph, labeling, vertex), D(0)), Le(D(3), degree))));
        var positive = All("u", carrier, Less(D(0), new Formula.Apply(labeling, [F.Id("u")])));
        var hypotheses = Implies(Call("Asymm", Call("Adj", graph)),
            Implies(Paren(positive), Implies(Call("Injective", labeling), result)));
        return All("V", F.Id("Type"),
            Seq(OpenBracket, Call("Fintype", carrier), CloseBracket, Sp,
                All("D", Call("Digraph", carrier),
                    All("f", new Formula.TypeArrow(carrier, F.Id("Int")), hypotheses))));
    }

    private static Formula ArcAndEdgeCounts()
    {
        var carrier = F.Id("V");
        var graph = F.Id("D");
        var equality = Equal(Call("edgeCount", graph), Call("card", Call("edgeFinset", Call("U", graph))));
        var statement = Implies(Call("Asymm", Call("Adj", graph)), equality);
        return All("V", F.Id("Type"),
            Seq(OpenBracket, Call("Fintype", carrier), CloseBracket, Sp,
                All("D", Call("Digraph", carrier), statement)));
    }

    private static Formula Bound()
    {
        var v = F.Id("V");
        var graph = F.Id("D");
        var n = Product(D(3), Call("card", v));
        var twiceCount = Product(D(2), Call("edgeCount", graph));
        var noIsolates = All("x", v, Less(D(0), Call("degree", Call("U", graph), F.Id("x"))));
        var conclusion = And(Le(n, twiceCount),
            Equivalent(Equal(n, twiceCount), Call("IsRegularOfDegree", Call("U", graph), D(3))));
        var hypotheses = Implies(Call("Asymm", Call("Adj", graph)),
            Implies(Call("IsDDMLabeling", graph, F.Id("f")), Implies(Paren(noIsolates), conclusion)));
        var forLabelings = All("f", new Formula.TypeArrow(v, F.Id("Int")), hypotheses);
        return All("V", F.Id("Type"),
            Seq(OpenBracket, Call("Fintype", v), CloseBracket, Sp,
                All("D", Call("Digraph", v), forLabelings)));
    }

    private static Formula Minimum()
    {
        var v = Call("Fin", D(2, 4));
        var graph = F.Id("D");
        var count = F.Id("m");
        var condition = Some("D", Call("Digraph", v),
            Some("f", new Formula.TypeArrow(v, F.Id("Int")),
                And(Call("Asymm", Call("Adj", graph)),
                    And(Call("Connected", Call("U", graph)),
                        And(Call("IsDDMLabeling", graph, F.Id("f")),
                            Equal(Call("edgeCount", graph), count))))));
        var counts = Seq(OpenBrace, count, Sp, Colon, Sp, F.Id("Nat"), Sp, Bar, Sp, condition, CloseBrace);
        return Call("IsLeast", counts, D(3, 6));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula Product(Formula a, Formula b) => Seq(a, Sp, Times, Sp, b);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Equivalent(Formula a, Formula b) => Paren(new Formula.Logic(a, FormulaLogicOperator.Iff, b));
}
