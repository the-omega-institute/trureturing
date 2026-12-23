using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class FixedMarginalTraceDistanceRegionDocument : IScribeDocumentDefinition
{
    private static Formula Complex => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));

    private const string Module = "D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceRegion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact jointly attainable leakage and distance for a fixed unit environment reference.",
        H("Exact fixed-marginal trace-distance regions"),
        Blocks(
            Item("scalar_system_upper_bound", "Square-root upper bound in a scalar system",
                ScalarUpper(),
                "When the system is one-dimensional the comparison reduces to the prescribed "
                + "rank-one environment projector. The pure-state trace-norm bound and concavity "
                + "of the square root give the estimate for all density states."),
            Item("scalar_system_region", "Exact region in a scalar system",
                Region(false),
                "In two orthonormal environment directions the witness has populations one minus "
                + "the leakage and the leakage. Its real off-diagonal entry has square equal to "
                + "distance squared minus leakage squared."),
            Item("nontrivial_system_region", "Exact region with at least two system and environment directions",
                Region(true),
                "Choose distinct system labels for the retained and escaped directions. Their "
                + "environment vectors are orthogonal, so the system marginal has no cross term. "
                + "The comparison adds a negative eigenvalue equal to minus the leakage on the "
                + "retained environment direction of the escaped system label."))));

    private static DocumentBlock Item(string declaration, string title, Formula formula, string explanation) =>
        Describe.Lean(
            DescribeId.Create(declaration.Replace('_', '-')),
            DeclarationHandle.Create(Module + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula ScalarUpper()
    {
        Formula s = F.Id("S"), b = F.Id("E"), a = F.Id("a"), x = F.Id("X");
        return AllStates(s, b, a, x, Implies(Call("Subsingleton", s),
            Le(Call("distance", a, x), Call("sqrt", Call("leakage", a, x)))));
    }

    private static Formula Region(bool nontrivialSystem)
    {
        Formula s = F.Id("S"), b = F.Id("E"), a = F.Id("a");
        Formula e = F.Id("e"), d = F.Id("d");
        Formula system = nontrivialSystem
            ? Call("Nontrivial", s)
            : And(Call("Nonempty", s), Call("Subsingleton", s));
        Formula radicand = Sub(Mul(D(4), e), Mul(D(3), Mul(e, e)));
        Formula upper = nontrivialSystem
            ? new Formula.Fraction(Add(e, Call("sqrt", radicand)), D(2))
            : Call("sqrt", e);
        Formula range = And(Le(D(0), e), And(Le(e, D(1)), And(Le(e, d), Le(d, upper))));
        return All([Bound("S", F.Id("Type")), Bound("E", F.Id("Type")),
                    Bound("a", new Formula.TypeArrow(b, Complex)), Bound("e", Real), Bound("d", Real)],
            Implies(Scope(s, b, a, And(system, Call("Nontrivial", b))),
                Iff(Attainable(s, b, a, e, d), range)));
    }

    private static Formula Attainable(Formula s, Formula b, Formula a, Formula e, Formula d)
    {
        Formula x = F.Id("X");
        return new Formula.BindMany(FormulaQuantifier.Exists, [Bound("X", Density(s, b))],
            And(EqTo(Call("leakage", a, x), e), EqTo(Call("distance", a, x), d)));
    }

    private static Formula AllStates(Formula s, Formula b, Formula a, Formula x, Formula body) =>
        All([Bound("S", F.Id("Type")), Bound("E", F.Id("Type")),
             Bound("a", new Formula.TypeArrow(b, Complex)), Bound("X", Density(s, b))],
            Implies(And(FiniteCoordinates(s, b), Call("UnitVector", a)),
                body));

    private static Formula Scope(Formula s, Formula b, Formula a, Formula extra) =>
        And(And(FiniteCoordinates(s, b), Call("UnitVector", a)), extra);

    private static Formula FiniteCoordinates(Formula s, Formula b) =>
        And(And(Call("Fintype", s), Call("Fintype", b)),
            And(Call("DecidableEq", s), Call("DecidableEq", b)));

    private static Formula Density(Formula s, Formula b) =>
        Call("DensityState", Call("Product", s, b));
    private static Formula Paren(Formula expression) => Seq(Open, expression, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula.BoundVariable Bound(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
    private static Formula All(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(Paren(left), FormulaLogicOperator.Iff, Paren(right));
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(Paren(left), FormulaLogicOperator.Implies, right);
    private static Formula EqTo(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Mul(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Add(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Sub(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
}
