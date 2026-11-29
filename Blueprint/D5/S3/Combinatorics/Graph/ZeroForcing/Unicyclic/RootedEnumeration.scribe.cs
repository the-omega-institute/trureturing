using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic;

internal sealed class RootedEnumerationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Certificates/mukherjeeray2026connected");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two child recurrences enumerate rooted selections by their number of initially colored vertices.",
        H("The two rooted states"),
        Blocks(
            Node("computed-root-state", "computedRootState", "One state for each omission flag",
                StateFormula(),
                "All values lie in the semiring of natural-coefficient polynomials in X. Fix c and the connectedness proof h. The residual graph is G with c.edgeSet deleted. For each vertex v, root(c,h,v) chooses a vertex of c.support reachable from v in the residual graph, using the existence proof in NativeForest. The depth(c,h,v) is the residual graph distance from that chosen root to v. Children(c,h,w) is the finite set of vertices v adjacent to w in the residual graph whose depth is depth(c,h,w)+1. Descendants are given by reflexive transitive closure of the child relation. PathChildren(c,h,w) is the subset of Children(c,h,w) consisting of u such that for every descendant v of u, any two children of v are equal, including the case where v is a leaf.",
                "For a unique cycle the two states enumerate selections containing the root and closed under taking parents. At every selected vertex at most one child can be omitted. An omitted child's rooted subtree must be a path. The false flag requires every child of the root to be selected. The true flag requires exactly one omitted path child."),
            Node("computed-root", "computedRoot", "Total at a vertex",
                RootFormula(),
                "For a natural round n, rootRounds(c,h,n,w) is a natural-coefficient polynomial. Round zero has value zero at every w. Round n+1 at w is the sum of the false and true branches in the state formula above, replacing each occurrence of computedRoot(c,h,v) by rootRounds(c,h,n,v). The supremum in the round bound is the Finset.univ supremum of depth over all vertices, and the subtraction is natural subtraction. The round bound is exactly that supremum minus the depth of w plus one.",
                "At a leaf the empty product gives X in the false state and the empty sum gives zero in the true state. For a unique cycle, restriction to child subtrees and disjoint union with the root preserve the labels and total size, and the specified round yields the rooted enumerator."))));

    private static DocumentBlock Node(string id, string declaration, string title, Formula formula,
        string definition, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(definition)), Paragraph(Text(explanation))), DescribeRole.Definition);

    private static Formula StateFormula()
    {
        Formula c = F.Id("c"), h = F.Id("h"), w = F.Id("w"), b = F.Id("b");
        Formula i = F.Id("i"), j = F.Id("j");
        Formula children = Call("Children", c, h, w);
        Formula eligible = Call("PathChildren", c, h, w);
        Formula zeroState = Seq(F.Id("X"), Sp, new Formula.Subscript(Prod, Member(j, children)), Sp,
            Call("computedRoot", c, h, j));
        Formula oneState = Seq(F.Id("X"), Sp, new Formula.Subscript(Sum, Member(i, eligible)), Sp,
            new Formula.Subscript(Prod, Member(j, Seq(children, Sp, Setminus, Sp, OpenBrace, i, CloseBrace))), Sp,
            Call("computedRoot", c, h, j));
        Formula branches = Seq(Left, OpenBrace, new Formula.Aligned([
            Seq(zeroState, Sp, Amp, Sp, Equal(b, F.Id("false"))),
            Seq(oneState, Sp, Amp, Sp, Equal(b, F.Id("true")))]), Right, Dot);
        return Disp(RootBinders(All("b", F.Id("Bool"), Equal(Call("computedRootState", c, h, w, b), branches))));
    }

    private static Formula RootFormula()
    {
        Formula c = F.Id("c"), h = F.Id("h"), w = F.Id("w"), v = F.Id("v");
        Formula maximum = Seq(new Formula.Subscript(Seq(Operatorname, Grp(F.Id("sup"))),
            Member(v, F.Id("V"))), Sp, Call("depth", c, h, v));
        Formula rounds = Seq(Open, maximum, Sp, Minus, Sp, Call("depth", c, h, w), Close, Sp, Plus, Sp, D(1));
        return Disp(RootBinders(Equal(Call("computedRoot", c, h, w), Call("rootRounds", c, h, rounds, w))));
    }

    private static Formula RootBinders(Formula body)
    {
        Formula v = F.Id("V"), g = F.Id("G"), a = F.Id("a");
        body = All("w", v, body);
        body = All("h", Call("Connected", g), body);
        body = All("c", Call("Walk", g, a, a), body);
        body = Inst(Call("Fintype", v), Inst(Call("DecidableEq", v), body));
        body = All("a", v, body);
        body = All("G", Call("SimpleGraph", v), body);
        return All("V", Seq(F.Id("Type"), Sp, F.Id("u")), body);
    }

    private static Formula Member(Formula element, Formula set) =>
        new Formula.Relation(element, FormulaRelationOperator.MemberOf, set);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, F.Id(name), Sp, Colon, Sp, type, Close, Comma, Sp, body);

    private static Formula Inst(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
