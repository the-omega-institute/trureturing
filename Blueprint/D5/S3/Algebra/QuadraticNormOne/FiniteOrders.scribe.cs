using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.QuadraticNormOne;

internal sealed class FiniteOrdersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/QuadraticNormOne/FiniteOrders";

    public DocumentDefinition Create()
    {
        Formula z = F.Id("z"), s = F.Id("s"), b = F.Id("b"), t = F.Id("t"), i = F.Id("i"), delta = F.Id("delta");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The elements of finite order in a quadratic algebra have order 1, 2, 3, 4 or 6, which is read off from trace and norm, the discriminant decides which orders occur, and over the rational numbers the elements of finite order in two such algebras are listed.",
            H("Elements of finite order in a quadratic algebra"),
            Blocks(
                Paragraph(Text("The elements of the algebra are z = x + yt with t² = bt + c. The trace tr(z) is 2x + by, the norm N(z) is x² + bxy − cy² and the discriminant δ, written delta, is b² + 4c. The word finite(z) means that some positive power of z is one, and ord(z) is the least positive exponent with this property.")),
                Paragraph(Text("The integers are assumed to be integrally closed in the coefficients. This means that only the integer zero becomes zero there, and that every root of a monic polynomial with integer coefficients is an integer.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("quadratic-order-classification", "order_classification", "Orders from trace and norm",
                    All(Vars(z), And(Same(Eq(C("ord", z), D(2)), Or(Eq(z, Neg(D(1))), And(Eq(C("N", z), Neg(D(1))), Eq(C("tr", z), D(0))))), Same(Eq(C("ord", z), D(3)), And(Eq(C("N", z), D(1)), Eq(C("tr", z), Neg(D(1))))), Same(Eq(C("ord", z), D(4)), And(Eq(C("N", z), D(1)), Eq(C("tr", z), D(0)))), Same(Eq(C("ord", z), D(6)), And(Eq(C("N", z), D(1)), Eq(C("tr", z), D(1)))), If(C("finite", z), Or(Eq(C("ord", z), D(1)), Eq(C("ord", z), D(2)), Eq(C("ord", z), D(3)), Eq(C("ord", z), D(4)), Eq(C("ord", z), D(6)))))),
                    "The coefficients lie in a commutative ring in which a nonzero integer multiple of an element is zero only for the element zero. The ring need not be a field.",
                    "The clauses come from Omega.QuadPoly.orderOf_classification."),
                Law("quadratic-orders-occur", "order_exists_iff", "Which orders occur",
                    And(Same(Some(Vars(z), Eq(C("ord", z), D(4))), Some(Vars(s), And(Ne(s, D(0)), Eq(Pow(s, D(2)), Neg(delta))))), Same(Some(Vars(z), Eq(C("ord", z), D(3))), Some(Vars(s), And(Ne(s, D(0)), Eq(Pow(s, D(2)), Neg(Times(D(3), delta)))))), Same(Some(Vars(z), Eq(C("ord", z), D(6))), Some(Vars(s), And(Ne(s, D(0)), Eq(Pow(s, D(2)), Neg(Times(D(3), delta)))))), Same(Some(Vars(z), And(Eq(C("ord", z), D(2)), Ne(z, Neg(D(1))))), Some(Vars(s), And(Ne(s, D(0)), Eq(Pow(s, D(2)), delta))))),
                    "The coefficients lie in a field, and s runs through its elements.",
                    "This is Omega.QuadPoly.exists_orderOf_iff."),
                Law("quadratic-finite-order-four", "finite_order_iff_square_neg_discriminant", "The elements of finite order when −δ is a square",
                    All(Vars(s, z), If(And(Ne(s, D(0)), Eq(Pow(s, D(2)), Neg(delta))), Same(C("finite", z), Or(Eq(z, D(1)), Eq(z, Neg(D(1))), Eq(z, Over(Minus(Times(D(2), t), b), s)), Eq(z, Neg(Over(Minus(Times(D(2), t), b), s))))))),
                    "The coefficients lie in a field.",
                    "This is Omega.QuadPoly.isOfFinOrder_iff_of_sq_eq_neg_discr."),
                Law("quadratic-finite-order-six", "finite_order_iff_square_neg_three_discriminant", "The elements of finite order when −3δ is a square",
                    All(Vars(s, z), If(And(Ne(s, D(0)), Eq(Pow(s, D(2)), Neg(Times(D(3), delta)))), Same(C("finite", z), Or(Eq(z, D(1)), Eq(z, Neg(D(1))), And(Or(Eq(C("tr", z), D(1)), Eq(C("tr", z), Neg(D(1)))), Or(Eq(C("linear", z), Over(D(3), s)), Eq(C("linear", z), Neg(Over(D(3), s))))))))),
                    "The coefficients lie in a field, and linear(z) is the coefficient of t.",
                    "This is Omega.QuadPoly.isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr."),
                Law("quadratic-finite-order-rational", "rational_finite_order_lists", "Two algebras over the rational numbers",
                    And(C("integrallyClosed", F.Id("Z"), F.Id("Q")), If(Eq(Pow(i, D(2)), Neg(D(1))), All(Vars(z), Same(C("finite", z), Or(Eq(z, D(1)), Eq(z, Neg(D(1))), Eq(z, i), Eq(z, Neg(i)))))), If(Eq(Pow(t, D(2)), Minus(t, D(1))), All(Vars(z), Same(C("finite", z), Or(Eq(z, D(1)), Eq(z, Neg(D(1))), Eq(z, t), Eq(z, Neg(t)), Eq(z, Minus(t, D(1))), Eq(z, Minus(D(1), t))))))),
                    "The first clause says that the integers are integrally closed in the rational numbers. In the second clause z = x + yi, and in the third one z = x + yt, with rational x and y.",
                    "The clauses are Omega.FiniteRatio.integersClosed, Omega.QuadPoly.rational_gaussian_isOfFinOrder_iff and rational_eisenstein_isOfFinOrder_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.Or, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula Over(Formula above, Formula below) => new Formula.Fraction(above, below);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
