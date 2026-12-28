using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class ScalarSchurCriterionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/ScalarSchurCriterion";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), x = F.Id("x"), y = F.Id("y");
        Formula form = Plus(Plus(Times(a, Sq(x)), Times(Times(Times(D(2), b), x), y)), Times(c, Sq(y)));
        Formula complement = Minus(a, Over(Sq(b), c));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Exact criteria for a rational quadratic form in two variables to be nonnegative or positive, by the Schur complement and by the coefficients.",
            H("Sign criteria for a quadratic form in two variables"),
            Blocks(
                Paragraph(Text("The coefficients a, b, c and the variables x, y are rational numbers, given as exact finite ratios and ordered by value. The Schur complement of c is a − b²/c.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("form-nonnegative-iff", "form_nonnegative_iff", "When the form is nonnegative",
                    All(Vars(a, b, c), Same(All(Vars(x, y), Le(D(0), form)), Or(And(Lt(D(0), c), Le(D(0), complement)), And(Eq(c, D(0)), Eq(b, D(0)), Le(D(0), a))))),
                    "For c = 0 the convention b²/0 = 0 would lose the condition b = 0, so this case is stated separately.",
                    "This is Omega.LagrangeSchur.scalarForm_nonneg_iff."),
                Law("form-positive-iff", "form_positive_iff", "When the form is positive",
                    All(Vars(a, b, c), Same(All(Vars(x, y), If(Not(And(Eq(x, D(0)), Eq(y, D(0)))), Lt(D(0), form))), And(Lt(D(0), c), Lt(D(0), complement)))),
                    "This is Omega.LagrangeSchur.scalarForm_pos_iff."),
                Law("form-nonnegative-iff-coefficients", "form_nonnegative_iff_coefficients", "The criterion without division",
                    All(Vars(a, b, c), Same(All(Vars(x, y), Le(D(0), form)), And(Le(D(0), a), Le(D(0), c), Le(Sq(b), Times(a, c))))),
                    "The two diagonal coefficients and the determinant are nonnegative. This one condition covers both cases of the first theorem.",
                    "This is Omega.LagrangeSchur.scalarForm_nonneg_iff_coefficients."))));
    }

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Over(Formula above, Formula below) => new Formula.Fraction(above, below);
    private static Formula Sq(Formula term) => new Formula.Power(term, D(2));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
