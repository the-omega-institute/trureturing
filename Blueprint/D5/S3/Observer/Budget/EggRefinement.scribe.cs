using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Budget;

internal sealed class EggRefinementDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Budget/EggRefinement.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When does a two-stage search recover every point within both budgets?",
        H("Adaptive search on a product of grids"),
        Blocks(
            Paragraph(Text(
                "On axis i there are N(i) blocks of M(i) positions. A point consists "
                + "of a block x and a position y in it, indexed from zero. Its index "
                + "on axis i is x(i) times M(i) plus y(i). A threshold test gives "
                + "one bit. The egg survives exactly when every index reaches its "
                + "threshold. Each test costs one drop.")),
            Paragraph(Text(
                "In compose(T,f), multiply every coarse threshold on axis i by M(i). "
                + "At a leaf with label a and b breaks, translate the thresholds and "
                + "guesses of f(b,a) by a(i) times M(i) on that axis. In Research #525, "
                + "with N = (6,6,1,1,1) and M = (1,1,6,6,6), the first tree searches "
                + "two coordinates. It can reserve a different search of the final "
                + "three coordinates for each break count.")),
            Node("product-bounds", "compose_bounds_iff",
                "What must each leaf leave for the second search?", Bounds(),
                "The functions eggBound and depth take the largest numbers of breaks "
                + "and drops over structural paths. Terminal(T,b,t,a) includes every "
                + "path to a leaf labeled a with b breaks and t drops, even if no input "
                + "can follow it. Translation changes neither maximum. Add each path's "
                + "costs to those of its continuation. Every such sum fits exactly when "
                + "both maxima for the combined tree fit."),
            Node("product-recovery", "correct_compose_iff",
                "Can the second search correct a wrong block?", Recovery(),
                "The proofs p and q certify the two budgets. The compiled strategy "
                + "is correct when it recovers every point. Scaled tests follow T on x, "
                + "so the actual number of breaks is breakCount(T,x). Every translated "
                + "guess lies in the selected block. Unique quotient and remainder "
                + "therefore force the block to be x. Inside that block, each translated "
                + "comparison has the same outcome as the residual comparison on y. "
                + "Recovering both digits is also sufficient since every point has such "
                + "a decomposition."))));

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
    private static Formula Plus(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Search(Formula n) => Call("SmallTree", n);
    private static Formula Point(Formula n) => Call("Point", n);

    private static Formula BindSearch(Formula body)
    {
        Formula sides = new Formula.TypeArrow(Fin(F.Id("d")), Nats());
        Formula suffix = new Formula.TypeArrow(Nats(),
            new Formula.TypeArrow(Point(F.Id("N")), Search(F.Id("M"))));
        Formula budgets = All("e", Nats(), All("h", Nats(), body));
        Formula stages = All("T", Search(F.Id("N")), All("f", suffix, budgets));
        return All("d", Nats(), All("N", sides, All("M", sides, stages)));
    }

    private static Formula Bounds()
    {
        Formula tree = F.Id("T"), e = F.Id("e"), h = F.Id("h");
        Formula b = F.Id("b"), t = F.Id("t"), y = F.Id("y");
        Formula full = Call("compose", tree, F.Id("f"));
        Formula globalBounds = Both(Le(Call("eggBound", full), e), Le(Call("depth", full), h));
        Formula next = Call("f", b, y);
        Formula localBounds = Both(Le(Plus(b, Call("eggBound", next)), e),
            Le(Plus(t, Call("depth", next)), h));
        Formula perPath = All("b", Nats(), All("t", Nats(), All("y", Point(F.Id("N")),
            Imp(Call("Terminal", tree, b, t, y), localBounds))));
        return BindSearch(new Formula.Logic(globalBounds, FormulaLogicOperator.Iff, perPath));
    }

    private static Formula Recovery()
    {
        Formula tree = F.Id("T"), f = F.Id("f"), x = F.Id("x"), y = F.Id("y");
        Formula full = Call("compose", tree, f);
        Formula compiled = Call("compile", full, F.Id("e"), F.Id("h"), F.Id("p"), F.Id("q"));
        Formula selected = Call("f", Call("breakCount", tree, x), x);
        Formula digits = Both(Eq(Call("eval", tree, x), x), Eq(Call("eval", selected, y), y));
        Formula local = All("x", Point(F.Id("N")), All("y", Point(F.Id("M")), digits));
        Formula recover = new Formula.Logic(Call("Correct", compiled), FormulaLogicOperator.Iff, local);
        Formula depth = All("q", Le(Call("depth", full), F.Id("h")), recover);
        return BindSearch(All("p", Le(Call("eggBound", full), F.Id("e")), depth));
    }
}
