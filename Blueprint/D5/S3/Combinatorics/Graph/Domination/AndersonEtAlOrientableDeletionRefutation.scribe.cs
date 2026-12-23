using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class AndersonEtAlOrientableDeletionRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/andersonetal2023orientabletotaldomination");

    private static readonly Formula V = F.Id("V"), G = F.Id("G"), Arc = F.Id("arc"),
        U = F.Id("u"), Vertex = F.Id("v"), S = F.Id("S"), N = F.Id("n");
    private static readonly Formula FinSix = Call("Fin", D(6));
    private static readonly Formula ArcType = Seq(Open, V, Sp, To, Sp, V, Sp, To, Sp, F.Id("Prop"), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting the opposite square vertex lowers the upper orientable total domination number from five to three.",
        H("A vertex deletion refutes Conjecture 2.7 on orientable total domination"),
        Blocks(
            Node("is-orientation", "IsOrientation", "Orientations of a simple graph",
                All("G", Call("SimpleGraph", V), WithArc(Iff(Call("IsOrientation", G, Arc),
                    Some("o", Call("Orientation", G), Eq(Seq(F.Id("o"), Dot, F.Id("arc")), Arc))))),
                "The existing Orientation structure requires every edge to yield exactly one arc and every arc to lie over an edge. The relation arc is the arc field of that structure.",
                fromLiterature: true),
            Node("is-valid", "IsValid", "Validity of an orientation",
                WithArc(Iff(Call("IsValid", Arc), All("v", V, Some("u", V, Forward(U, Vertex))))),
                "Every vertex has positive in-degree.", fromLiterature: true),
            Node("total-dominates", "TotalDominates", "Total dominating sets",
                WithArc(All("S", Call("Set", V), Iff(Call("TotalDominates", Arc, S),
                    All("v", V, Some("u", V, And(Member(U, S), Forward(U, Vertex))))))),
                "Membership in the set gives no exemption from the in-neighbor requirement.",
                fromLiterature: true),
            Node("total-domination", "totalDomination", "Minimum cardinality for one orientation",
                WithArc(Eq(Call("totalDomination", Arc), Call("sInf",
                    Comprehension("n", F.Id("Nat"), Some("S", Call("Set", V),
                        And(Call("TotalDominates", Arc, S), Eq(Call("ncard", S), N))))))),
                "On a finite graph in a valid orientation, the full vertex set total dominates and the infimum is attained.",
                fromLiterature: true),
            Node("upper-total-domination", "upperTotalDomination", "Maximum over valid orientations",
                All("G", Call("SimpleGraph", V), Eq(Call("upperTotalDomination", G), Call("sSup",
                    Comprehension("n", F.Id("Nat"), Some("arc", ArcType,
                        And(Call("IsOrientation", G, Arc), And(Call("IsValid", Arc),
                            Eq(Call("totalDomination", Arc), N)))))))),
                "The paper takes the maximum over valid orientations. Whenever a valid orientation exists on a finite graph, the supremum is attained.",
                fromLiterature: true),
            Node("claim", "claim", "Conjecture 2.7 on its whole domain", Iff(F.Id("claim"), ClaimBody()),
                "On page 7 of arXiv:2311.16307v1, Conjecture 2.7 reads “Let G be a graph in C and v ∈ V(G) such that G − v ∈ C. Then DOMₜ(G) ≤ DOMₜ(G − v) + 1.” The class C consists of the connected graphs containing a cycle. The Lean statement quantifies over finite simple graphs and uses induced vertex deletion.",
                fromLiterature: true, bindsType: false),
            Node("edges", "edges", "The seven reference edges",
                Eq(F.Id("edges"), new Formula.SetLiteral([
                    Pair(0, 1), Pair(1, 2), Pair(2, 0), Pair(0, 3), Pair(3, 5), Pair(5, 4), Pair(4, 0)])),
                "The ordered pairs list each edge of the triangle and square once. The two cycles share vertex zero.",
                bindsType: false),
            Node("graph", "graph", "The underlying six-vertex simple graph",
                All("u", FinSix, All("v", FinSix, Iff(Adj(F.Id("graph"), U, Vertex),
                    Or(Member(Pair(U, Vertex), F.Id("edges")), Member(Pair(Vertex, U), F.Id("edges")))))),
                "Symmetrizing the seven pairs gives a loopless simple graph.", bindsType: false),
            Node("removed", "removed", "The deleted vertex", Eq(F.Id("removed"), D(5)),
                "Vertex five is opposite the common vertex of the two cycles on the square.",
                bindsType: false),
            Node("deletion", "deletion", "The induced deletion",
                Eq(F.Id("deletion"), Call("induce", Comprehension("u", FinSix, Ne(U, F.Id("removed"))),
                    F.Id("graph"))),
                "The induced graph keeps the triangle and gives vertex zero two leaves, three and four.",
                bindsType: false),
            Node("result", "result", "Exact negation of Conjecture 2.7", Not(ClaimBody()),
                "Both graphs are connected and contain the triangle. The forward subset of reference edges encodes each orientation. The finite maximum uses minima from orientations with positive in-degree at every vertex. Every vertex subset is represented by a finset with the same cardinality. Lean checks that the finite extrema agree with the paper's definitions and evaluates them to five and three. The resulting strict inequality is 5 > 3 + 1.",
                bindsType: false, role: DescribeRole.Theorem,
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("anderson-et-al-2023-orientable-total-domination-conjecture-2-7"),
                    ResolutionKind.Refuted)),
            Paragraph(Text("Proposition 2.3 of Anderson, Dravec, Johnston and Kuenzel gives the five-vertex value. Blázsik and Nagy, arXiv:2411.04560v1, Theorem 1.3, give the six-vertex value because the witness is in their family F3. Retention of the conjecture in the journal version is unverified."))),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Graph/Coloring/OrientationCoefficients"))]));

    private static DocumentBlock Node(string id, string selector, string title, Formula formula, string prose,
        bool fromLiterature = false, bool bindsType = true, DescribeRole role = DescribeRole.Definition,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + selector), H(title),
            StatementSource.FromAuthor(Disp(bindsType ? All("V", F.Id("Type"), formula) : formula)),
            fromLiterature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))),
            role, resolution);

    private static Formula ClaimBody()
    {
        Formula deleted = Call("induce", Comprehension("u", V, Ne(U, Vertex)), G);
        Formula bound = Leq(Call("upperTotalDomination", G),
            new Formula.Binary(Call("upperTotalDomination", deleted), FormulaBinaryOperator.Add, D(1)));
        return All("V", F.Id("Type"), Seq(Forall, Sp, OpenBracket, Call("Finite", V), CloseBracket, Comma, Sp,
            All("G", Call("SimpleGraph", V), All("v", V,
                Implies(Call("Connected", G), Implies(Not(Call("IsAcyclic", G)),
                    Implies(Call("Connected", deleted), Implies(Not(Call("IsAcyclic", deleted)), bound))))))));
    }

    private static Formula WithArc(Formula body) => All("arc", ArcType, body);
    private static Formula Adj(Formula graph, Formula u, Formula v) => Call("Adj", graph, u, v);
    private static Formula Forward(Formula u, Formula v) => new Formula.Apply(Arc, [u, v]);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Pair(byte u, byte v) => Pair(D(u), D(v));
    private static Formula Pair(Formula u, Formula v) => Seq(Open, u, Comma, Sp, v, Close);
    private static Formula Comprehension(string name, Formula type, Formula condition) =>
        Seq(OpenBrace, F.Id(name), Sp, Colon, Sp, type, Sp, Mid, Sp, condition, CloseBrace);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Not(Formula a) => new Formula.Not(a);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula Leq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Member(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
}
