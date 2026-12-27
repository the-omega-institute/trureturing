using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class RationalSchurMinimumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/RationalSchurMinimum";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        Formula b = F.Id("b");
        Formula c = F.Id("c");
        Formula n = F.Id("n");
        Formula i = F.Id("i");
        Formula k = F.Id("k");
        Formula m = F.Id("M");
        Formula bk = At(b, k);
        Formula ck = At(c, k);
        Formula yk = At(y, k);
        Formula positive = All(k, Lt(D(0), ck));
        Formula residual = Times(Paren(Minus(a, Total(k, new Formula.Fraction(Sq(bk), ck)))), Sq(x));
        Formula Form(Formula value) => Plus(Times(a, Sq(x)), Total(k, Paren(Plus(
            Times(Times(Times(D(2), bk), x), value), Times(ck, Sq(value))))));
        Formula shift = Paren(new Formula.Negate(Times(new Formula.Fraction(bk, ck), x)));
        Formula coupling = C("beta", k);
        Formula reach = Minus(a, Total(k, new Formula.Fraction(Sq(coupling), ck)));
        Formula VectorForm(Formula value) => Plus(a, Total(k, Paren(Plus(
            Times(Times(D(2), coupling), value), Times(ck, Sq(value))))));
        Formula vectorShift = Paren(new Formula.Negate(new Formula.Fraction(coupling, ck)));
        Formula nonzero = All(k, Ne(ck, D(0)));
        Formula rows = All(k, Eq(coupling, Total(Lt(i, n), Times(C("M", k, i), At(x, i)))));
        Formula Squares(Formula offset) => Total(k, Times(ck, Sq(Paren(Plus(yk, offset)))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Completed squares for diagonal rational blocks; attained minimum for positive pivots.",
            H("Schur completion and minimum for a diagonal rational block"),
            Blocks(
                Paragraph(Text("All numbers are exact finite ratios, compared by value. A quadratic form has finitely many eliminated coordinates yₖ, and there may be none. The eliminated block is diagonal: the coordinate yₖ has the pivot cₖ, and no product of two different eliminated coordinates occurs.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("diagonal-schur-completion", "diagonal_schur_completion", "Completed squares with one retained variable",
                    All(Vars(a, x, b, c, y), If(nonzero, Eq(Form(yk),
                        Plus(residual, Squares(Times(new Formula.Fraction(bk, ck), x)))))),
                    "The number bₖ couples yₖ to the retained variable x. The pivots may have either sign.",
                    "This is Omega.LagrangeSchur.diagonal_schur_complete."),
                Law("vector-schur-completion", "vector_schur_completion", "Completed squares with a retained vector",
                    All(Vars(a, n, x, m, c, y, F.Id("beta")), If(And(nonzero, rows), Eq(VectorForm(yk),
                        Plus(Paren(reach), Squares(new Formula.Fraction(coupling, ck)))))),
                    "The retained vector x has n coordinates, numbered from 0. The number beta(k) is the dot product of x with the k-th row of the coupling matrix M. The number a stands for the value of the retained quadratic form at x, and the theorem holds for every rational a. The pivots may have either sign.",
                    "This is Omega.LagrangeSchur.vector_schur_complete."),
                Law("diagonal-schur-minimum", "diagonal_schur_minimum", "The minimum with one retained variable",
                    All(Vars(a, x, b, c), If(positive, And(All(y, Le(residual, Form(yk))), Eq(Form(shift), residual)))),
                    "The number bₖ couples yₖ to the retained variable x. The residual is a lower bound for every choice of the eliminated coordinates, and the simultaneous shifts attain it.",
                    "This is Omega.LagrangeSchur.diagonal_schur_min."),
                Law("vector-schur-minimum", "vector_schur_minimum", "The minimum with a retained vector",
                    All(Vars(a, n, x, m, c, F.Id("beta")), If(And(positive, rows),
                        And(All(y, Le(reach, VectorForm(yk))), Eq(VectorForm(vectorShift), reach)))),
                    "The retained vector x has n coordinates, numbered from 0. The number beta(k) is the dot product of x with the k-th row of the coupling matrix M. The number a stands for the value of the retained quadratic form at x, and the theorem holds for every rational a.",
                    "This is Omega.LagrangeSchur.vector_schur_min."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Sq(Formula term) => new Formula.Power(term, D(2));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula At(Formula family, Formula index) => new Formula.Subscript(family, index);
    private static Formula Total(Formula index, Formula body) => Seq(Sum, Underscore, Grp(index), Sp, body);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
