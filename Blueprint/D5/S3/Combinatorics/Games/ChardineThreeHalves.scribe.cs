using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games;

internal sealed class ChardineThreeHalvesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Games/ChardineThreeHalves";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Analysis/chardine2026highaltitude");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Witnessed up-steps in a finite sign walk are at most three halves of its descents.",
        H("Chardine's three-halves bound"),
        Blocks(
            Node("walk", "Walk", "Unit steps", WalkStatement(),
                "Each of the first N increments is +1 or −1. The initial height is any integer.",
                AssessedProvenance.FromLiterature(Source)),
            Node("wit", "Wit", "Relative-area witness", WitStatement(),
                "Definition 3.1 uses the half-open window starting at the source and ending before the target. "
                + "The predicate is used only for strictly earlier sources in the witnessed-rise count.",
                AssessedProvenance.FromLiterature(Source)),
            Node("rises", "W", "Witnessed rises", CountStatement(true),
                "Each rising target time counts once if it has an earlier source with relative area −1.",
                AssessedProvenance.FromLiterature(Source)),
            Node("descents", "D", "Descents", CountStatement(false),
                "Each falling step among the first N steps counts once.",
                AssessedProvenance.FromLiterature(Source)),
            Node("result", "result", "The three-halves bound", ResultStatement(),
                "Charge a witnessed rise from height q to the last earlier descent from q+1 if it exists. "
                + "Otherwise its witness contains a descent from q−1 and the rise is the first from q. "
                + "For a height r with one descent and a charge of the second kind, the competing rises from r+1 "
                + "force three descents from r+1 per charge of the first kind, strictly before the sole descent from r. "
                + "Compare their relative areas at the first and last targets and at their corresponding sources. "
                + "A descending pass allocates one unit per height with both charges on its sole descent. "
                + "At each level the number of units that cannot be retained is at most one. "
                + "It goes two levels down if that level lacks the two charges on a sole descent, and one level down otherwise, "
                + "where the collision estimate guarantees at least three descents. "
                + "Conservation of the two pending arrival counts gives the bound on the sum of the charges.",
                AssessedProvenance.FromRepo(Source), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chardine-2026-problem-9-2"), ResolutionKind.Proved)))));

    private static DocumentBlock Node(string id, string name, string title, Formula formula, string prose,
        AssessedProvenance provenance, DescribeRole role = DescribeRole.Definition,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("chardine-three-halves-" + id),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Int => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula At(Formula i) => new Formula.Apply(F.Id("u"), [i]);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula AllWalk(Formula body) => All("u", new Formula.TypeArrow(Nat, Int), body);
    private static Formula AllPrefix(Formula body) => AllWalk(All("N", Nat, body));
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula Equal(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula Less(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThan, b);
    private static Formula Leq(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), op, Seq(Open, b, Close));
    private static Formula And(Formula a, Formula b) => Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Imp(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula IffFormula(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Rise(Formula i) => Equal(At(Add(i, D(1))), Add(At(i), D(1)));
    private static Formula Fall(Formula i) => Equal(At(Add(i, D(1))), Subtract(At(i), D(1)));

    private static Formula WalkStatement()
    {
        var u = F.Id("u"); var n = F.Id("N"); var i = F.Id("i");
        return AllPrefix(IffFormula(Call("Walk", u, n), All("i", Nat, Imp(Less(i, n), Or(Rise(i), Fall(i))))));
    }

    private static Formula WitStatement()
    {
        var u = F.Id("u"); var s = F.Id("s"); var t = F.Id("t"); var i = F.Id("i");
        var area = Seq(new Formula.Subscript(Sum, Seq(Leq(s, i), Sp, Lt, Sp, t)), Sp,
            Open, Subtract(At(i), At(s)), Close);
        return AllWalk(All("s", Nat, All("t", Nat, IffFormula(Call("Wit", u, s, t),
            And(Equal(At(t), Add(At(s), D(1))), Equal(area, Seq(Minus, D(1))))))));
    }

    private static Formula CountStatement(bool rises)
    {
        var u = F.Id("u"); var n = F.Id("N"); var s = F.Id("s"); var t = F.Id("t");
        var wanted = rises ? And(Rise(t), Some("s", Nat, And(Less(s, t), Call("Wit", u, s, t)))) : Fall(t);
        var times = Seq(OpenBrace, t, Colon, Nat, Sp, Mid, Sp, And(Less(t, n), wanted), CloseBrace);
        return AllPrefix(Equal(Call(rises ? "W" : "D", u, n), new Formula.Absolute(times)));
    }

    private static Formula ResultStatement()
    {
        var u = F.Id("u"); var n = F.Id("N");
        return AllPrefix(Imp(Call("Walk", u, n),
            Leq(Multiply(D(2), Call("W", u, n)), Multiply(D(3), Call("D", u, n)))));
    }
}
