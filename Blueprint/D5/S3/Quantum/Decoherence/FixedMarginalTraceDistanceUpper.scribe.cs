using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class FixedMarginalTraceDistanceUpperDocument : IScribeDocumentDefinition
{
    private static Formula Complex => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));

    private const string Module = "D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceUpper.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Upper estimates for distance to a pure environment reset with the system marginal retained.",
        H("Upper estimates for fixed-marginal trace distance"),
        Blocks(
            Item("general_upper_bound", "Upper bound for the actual-marginal distance", GeneralUpper(),
                "For a pure state the subtraction of the retained compression has a two-dimensional "
                + "Hermitian block with trace equal to leakage and determinant equal to minus the product "
                + "of leakage and retained mass. Spectral decomposition and the weighted square-root "
                + "inequality extend the norm bound to mixed states. The remaining comparison term is "
                + "positive with trace equal to the leakage. The projection estimate is the projection "
                + "case of Regula, Lami, and Datta, Tight relations and equivalences between smooth "
                + "relative entropies, Lemma 6, equation (56), arXiv:2501.12447v5."),
            Item("scalar_two_level_region", "Exact region for a scalar system and a two-level environment",
                ScalarRegion(),
                "For the first environment basis vector, the determinant bounds the distance by the "
                + "square root of the leakage. An off-diagonal entry with square equal to distance squared "
                + "minus leakage squared realizes every admissible pair, with diagonal populations "
                + "one minus the leakage and the leakage."))));

    private static DocumentBlock Item(string declaration, string title, Formula formula, string explanation) =>
        Describe.Lean(
            DescribeId.Create(declaration.Replace('_', '-')),
            DeclarationHandle.Create(Module + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula GeneralUpper()
    {
        Formula s = F.Id("S"), b = F.Id("E"), a = F.Id("a"), x = F.Id("X");
        Formula e = Call("leakage", a, x);
        Formula radicand = Sub(Mul(D(4), e), Mul(D(3), Mul(e, e)));
        Formula upper = new Formula.Fraction(Add(e, Call("sqrt", radicand)), D(2));
        return AllStates(s, b, a, x, Le(Call("distance", a, x), upper));
    }

    private static Formula ScalarRegion()
    {
        Formula e = F.Id("e"), d = F.Id("d");
        Formula region = And(Le(D(0), e), And(Le(e, D(1)), And(Le(e, d), Le(d, Call("sqrt", e)))));
        return All([Bound("e", Real), Bound("d", Real)], Iff(
            Attainable(F.Id("Unit"), Call("Fin", D(2)), Call("firstBasisVector", Call("Fin", D(2))), e, d),
            region));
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
