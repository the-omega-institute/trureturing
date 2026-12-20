using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Transversals;

internal sealed class HaxellDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local degree-sum bounds provide an independent set choosing exactly one vertex from each disjoint nonempty part.",
        H("Lopsided Haxell independent transversals"),
        Blocks(Describe.Lean(
            DescribeId.Create("lopsided-exact-transversal"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Transversals/Haxell.exists_isIndepSet_card_inter_eq_one_of_degree_add_max_le"),
            H("An independent exact transversal"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/GraphInvariants/formalpapers2026haxell")),
            Blocks(
                Paragraph(Text("Let V and I be finite types with Fintype instances, let V have decidable equality, and let H be a simple graph on V with decidable adjacency. Let P assign a finite vertex set to each index. Suppose the parts are pairwise disjoint and nonempty. For natural numbers D and d(i), suppose d(i) is at most D and every vertex in P(i) has degree at most d(i). Require |P(i)| at least D+d(i) only for indices with d(i) at least one. There is a finite H-independent set T contained in the union of the P(i), with |T intersect P(i)| exactly one for every index.")),
                Paragraph(Text("Both empty index and empty vertex types are included. If there are no indices, the empty set is an exact transversal. Nonemptiness of a part is required separately from the size condition. A zero-degree part needs no bound involving D: each of its vertices is isolated, so one can add a chosen vertex without creating an edge. Positive and zero local degrees can occur in the same family.")),
                Paragraph(Text("For positive local degrees, extend a partial transversal using a feasible sequence of independent vertices. Each successive vertex reaches a new cluster of represented parts. Counting neighbors leaves an available next vertex. If it has no neighbor in the partial transversal, insertion either completes the transversal or improves an earlier cluster digit. Otherwise append it to the feasible sequence. A finite positional weight strictly decreases in either improvement branch. Induction on that weight completes the extension, and induction on the number of parts yields a full transversal. Add the isolated representatives and then select one vertex from each intersection. Pairwise disjointness gives exact-one intersections, while taking the image of this selection gives containment in the parts union.")),
                Paragraph(Text("One consequence concerns any ambient metric space X and any real radius R. Let I be finite, let N be a natural number at least one, and suppose every actual closed ball of radius R is finite and has at most N elements. If pairwise disjoint finite lists L(i) each have at least 4N elements, there is a choice y(i) in L(i) with dist(y(i),y(j)) greater than R whenever i differs from j. Restrict the distance-conflict graph to the finite union of the lists, joining distinct vertices at distance at most R. Its neighbor set injects into the actual ambient closed ball, so each local degree is at most N. Apply the transversal theorem with D=N and constant d(i)=N; its size threshold 2N follows from 4N. Exact-one intersections choose representatives, and disjointness makes representatives from different lists distinct. Independence then gives the strict distance bound. The reduction includes negative R and empty I and requires no finiteness assumption on X."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var vertex = V("V");
        var index = V("I");
        var part = A(V("P"), V("i"));
        var degreeBound = A(V("d"), V("i"));
        var finiteVertices = A(V("Finset"), vertex);
        var disjoint = A(V("Pairwise"), Lam("i", index, Lam("j", index,
            A(V("Disjoint"), part, A(V("P"), V("j"))))));
        var nonempty = All("i", index, A(Q("Finset", "Nonempty"), part));
        var bounds = All("i", index, Le(degreeBound, V("D")));
        var degrees = All("i", index, All("x", vertex,
            Implies(Member(V("x"), part),
                Le(A(Q("SimpleGraph", "degree"), V("H"), V("x")), degreeBound))));
        var sizes = All("i", index, Implies(Le(D(1), degreeBound),
            Le(A(Q("Nat", "add"), V("D"), degreeBound), Card(part))));
        var independent = A(Q("SimpleGraph", "IsIndepSet"), V("H"),
            Parenthesized(Seq(V("T"), Colon, Sp, A(V("Set"), vertex))));
        var union = A(Q("Finset", "biUnion"), Q("Finset", "univ"), V("P"));
        var contained = new Formula.Relation(V("T"), FormulaRelationOperator.SubsetOf, union);
        var exactOne = All("i", index, new Formula.Relation(
            Card(A(Q("Finset", "inter"), V("T"), part)),
            FormulaRelationOperator.Equal, D(1)));
        Formula result = Some("T", finiteVertices,
            And(independent, And(contained, exactOne)));
        result = Implies(sizes, result);
        result = Implies(degrees, result);
        result = Implies(bounds, result);
        result = Implies(nonempty, result);
        result = Implies(disjoint, result);
        result = All("P", Arrow(index, finiteVertices), result);
        result = All("d", Arrow(index, V("Nat")), result);
        result = All("D", V("Nat"), result);
        result = Inst(A(V("Fintype"), index), result);
        result = All("I", new Formula.Subscript(V("Type"), V("v")), result);
        result = Inst(A(V("DecidableRel"), A(Q("SimpleGraph", "Adj"), V("H"))), result);
        result = All("H", A(V("SimpleGraph"), vertex), result);
        result = Inst(A(V("DecidableEq"), vertex), result);
        result = Inst(A(V("Fintype"), vertex), result);
        return All("V", new Formula.Subscript(V("Type"), V("u")), result);
    }

    private static Formula V(string name) => F.Id(name);
    private static Formula Q(string owner, string name) =>
        Seq(Operatorname, Grp(V(owner)), Dot, Operatorname, Grp(V(name)));
    private static Formula A(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Lam(string name, Formula type, Formula body) =>
        Parenthesized(Seq(V(name), Colon, Sp, type, Sp, Mapsto, Sp, body));
    private static Formula Arrow(Formula source, Formula target) => new Formula.TypeArrow(source, target);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Parenthesized(Seq(V(name), Colon, Sp, type)), Comma, Sp, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        Seq(Exists, Sp, Parenthesized(Seq(V(name), Colon, Sp, type)), Comma, Sp, body);
    private static Formula Inst(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Card(Formula value) => A(Q("Finset", "card"), value);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Member(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.And, Parenthesized(b));
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
}
