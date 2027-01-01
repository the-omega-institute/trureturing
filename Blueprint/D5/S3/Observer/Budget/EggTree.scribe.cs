using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Budget;

internal sealed class EggTreeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Budget/EggTree.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A first search can spend more eggs on its shorter paths. "
        + "How can the next search exploit the resources that remain?",
        H("Composing threshold searches under two budgets"),
        Blocks(
            Paragraph(Text(
                "A point has d coordinates with N(i) possible values on axis i. "
                + "Each query compares all coordinates at once and returns one bit. "
                + "A break spends one egg. Either outcome costs one query. "
                + "A leaf returns a guess and spends nothing.")),
            Paragraph(Text(
                "For a search tree T, eggBound and depth are the largest numbers of "
                + "breaks and queries on any path. Terminal(T,b,t,y) records one path "
                + "to a leaf labeled y with b breaks in t queries. This includes paths "
                + "that no point can follow. In andThen(T,f) that leaf is replaced "
                + "by f(b,y). The two maxima may occur on different paths.")),
            Node("prediction-compile", "prediction_compile",
                "Adding budget indices preserves the guess", Prediction(false),
                "The compiler uses proofs p and q that the tree fits e eggs and h queries. "
                + "At a leaf it returns the guess. At a query both budgets must be positive. "
                + "Both children have one fewer query, and only the broken child loses "
                + "an egg. The indexed strategy and the tree take the same branch on x, "
                + "so induction gives the same guess."),
            Node("substitution-bounds", "andThen_bounds_iff",
                "Which budgets suffice for the substituted tree?", Bounds(),
                "Fix a path through T. The continuation starts with the costs of that "
                + "path already incurred. The maximum of each resulting cost is bounded "
                + "by its maximum over the entire tree. Conversely carry both costs "
                + "down the tree. On the broken edge the continuation receives one "
                + "additional break. The two child bounds combine by taking maxima."),
            Node("continuation-prediction", "prediction_compileAndThen",
                "Which continuation runs?", Prediction(true),
                "Evaluation on x reaches a leaf whose label is eval(T,x) after "
                + "breakCount(T,x) breaks. Substitution selects the continuation "
                + "using those two observations. It runs on the same hidden point. "
                + "The compilation theorem then transfers this prediction to the "
                + "indexed strategy."))));

    private static DocumentBlock Node(string id, string name, string title, Formula formula,
        string explanation) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula Nats() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Fin(Formula n) => Call("Fin", n);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string x, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(x), domain, body);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Both(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Grid(Formula body) =>
        All("d", Nats(), All("N", new Formula.TypeArrow(Fin(F.Id("d")), Nats()), body));
    private static Formula Plus(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Search(Formula n) => Call("SmallTree", n);
    private static Formula Point(Formula n) => Call("Point", n);
    private static Formula Suffix(Formula n) =>
        new Formula.TypeArrow(Nats(), new Formula.TypeArrow(Point(n), Search(n)));

    private static Formula BindSearch(bool composed, Formula body)
    {
        Formula n = F.Id("N");
        var budgets = All("e", Nats(), All("h", Nats(), body));
        return Grid(All("T", Search(n), composed ? All("f", Suffix(n), budgets) : budgets));
    }

    private static Formula Bounds()
    {
        Formula tree = F.Id("T"), e = F.Id("e"), h = F.Id("h");
        Formula b = F.Id("b"), t = F.Id("t"), y = F.Id("y");
        Formula full = Call("andThen", tree, F.Id("f"));
        Formula globalBounds = Both(Le(Call("eggBound", full), e), Le(Call("depth", full), h));
        Formula next = Call("f", b, y);
        Formula localBounds = Both(Le(Plus(b, Call("eggBound", next)), e),
            Le(Plus(t, Call("depth", next)), h));
        Formula perPath = All("b", Nats(), All("t", Nats(), All("y", Point(F.Id("N")),
            Imp(Call("Terminal", tree, b, t, y), localBounds))));
        return BindSearch(true, new Formula.Logic(globalBounds, FormulaLogicOperator.Iff, perPath));
    }

    private static Formula Prediction(bool composed)
    {
        Formula tree = F.Id("T"), x = F.Id("x"), f = F.Id("f");
        Formula source = composed ? Call("andThen", tree, f) : tree;
        Formula selected = composed
            ? Call("f", Call("breakCount", tree, x), Call("eval", tree, x))
            : tree;
        Formula strategy = Call("compile", source, F.Id("e"), F.Id("h"), F.Id("p"), F.Id("q"));
        Formula same = Eq(Call("prediction", strategy, x), Call("eval", selected, x));
        Formula pointwise = All("x", Point(F.Id("N")), same);
        Formula depth = All("q", Le(Call("depth", source), F.Id("h")), pointwise);
        return BindSearch(composed, All("p", Le(Call("eggBound", source), F.Id("e")), depth));
    }
}
