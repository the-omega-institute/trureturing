using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class InteriorSupportDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/InteriorSupport.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Column starts and local boundary losses determine whether an earlier surviving vertex supports a distinguished deletion.",
        H("Interior support in the ladder"),
        Blocks(
            Describe.Lean(DescribeId.Create("ladder-incoming-loss"), DeclarationHandle.Create(Owner + "incomingLoss"),
                H("Incoming boundary loss"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The indicator is one when the predecessor boundary index belongs to the lost boundaries of the deletion, and zero otherwise. At width two the predecessor and successor columns coincide, while the incoming and outgoing boundary indices are distinct."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ladder-interior-support"),
                DeclarationHandle.Create(Owner + "interior_support_iff"),
                H("Exact support criterion"), StatementSource.FromAuthor(Disp(Criterion())),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The seam parameter ranges over the circular and Möbius row graphs. The first coordinate of a vertex is its column. The set P supplies at least two surviving candidates distinct from v. A candidate supports v if each of the two separate single deletions from d leaves a disconnected survivor graph.")),
                    Paragraph(Text("The full successor column provides two more surviving vertices, so either deletion leaves a nonempty graph. Deleting v loses its outgoing boundary exactly when its column becomes empty. This cancels the occupancy loss in the start-count update, leaving just the incoming boundary loss.")),
                    Paragraph(Text("At zero starts there is no support. At one start, v must lose its incoming boundary and a candidate must lose strictly more boundaries than occupied columns. At two or more starts, deleting v still leaves at least two starts. Two different candidate deletions cannot both reconnect the graph because their induced complements cover the original survivor set and share v."))),
                DescribeRole.Theorem))));

    private static Formula Criterion()
    {
        var n = F.Id("n");
        var h = F.Id("h");
        var t = F.Id("t");
        var d = F.Id("d");
        var v = F.Id("v");
        var p = F.Id("P");
        var w = F.Id("w");
        var r = F.Id("r");
        var vertex = Call("Vertex", n);
        var starts = Call("startCount", t, h, d);
        var candidate = Rel(w, FormulaRelationOperator.MemberOf, p);
        var survives = NotMember(w, d);

        Formula DisconnectedAfter(Formula a) =>
            new Formula.Not(Call("Connected", Call("rowSurvivorGraph", t, h, Call("insert", a, d))));

        var support = Bind(FormulaQuantifier.Exists, "w", vertex,
            And(candidate, And(DisconnectedAfter(v), DisconnectedAfter(w))));
        var loss = Rel(Call("occupancyLoss", d, w), FormulaRelationOperator.LessThan,
            Call("card", Call("lostBoundaries", t, h, d, w)));
        var oneStart = And(Rel(starts, FormulaRelationOperator.Equal, D(1)),
            And(Rel(Call("incomingLoss", t, h, d, v), FormulaRelationOperator.Equal, D(1)),
                Group(Bind(FormulaQuantifier.Exists, "w", vertex, And(candidate, loss)))));
        var criterion = new Formula.Logic(Group(support), FormulaLogicOperator.Iff,
            Group(new Formula.Logic(Rel(D(2), FormulaRelationOperator.LessThanOrEqual, starts),
                FormulaLogicOperator.Or, Group(oneStart))));
        var successorRow = Seq(Open, Call("next", Call("fst", v)), Comma, Sp, r, Close);
        var fullSuccessor = ForAll("r", F.Id("Bool"), NotMember(successorRow, d));
        var candidatesSurvive = ForAll("w", vertex, Implies(candidate, survives));
        var hypotheses = Implies(NotMember(v, d), Implies(Group(fullSuccessor),
            Implies(Rel(D(2), FormulaRelationOperator.LessThanOrEqual, Call("card", p)),
                Implies(NotMember(v, p), Implies(Group(candidatesSurvive), Group(criterion))))));
        var parameters = ForAll("t", F.Id("Bool"),
            ForAll("h", Rel(D(2), FormulaRelationOperator.LessThanOrEqual, n),
                ForAll("d", Call("Finset", vertex), ForAll("v", vertex,
                    ForAll("P", Call("Finset", vertex), hypotheses)))));
        return ForAll("n", Seq(Mathbb, Grp(F.Id("N"))),
            Seq(OpenBracket, Call("NeZero", n), CloseBracket, Comma, Sp, parameters));
    }

    private static Formula.Logic And(Formula left, Formula right) =>
        new(left, FormulaLogicOperator.And, right);

    private static Formula.Logic Implies(Formula left, Formula right) =>
        new(left, FormulaLogicOperator.Implies, right);

    private static Formula Group(Formula body) => Seq(Open, body, Close);

    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);

    private static Formula NotMember(Formula item, Formula set) =>
        new Formula.Not(Group(Rel(item, FormulaRelationOperator.MemberOf, set)));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula ForAll(string name, Formula domain, Formula body) =>
        Seq(Forall, Sp, Group(Seq(F.Id(name), Sp, Colon, Sp, domain)), Comma, Sp, body);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);
}
