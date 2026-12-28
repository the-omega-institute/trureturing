using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class NewtonRecursionErrorBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/NewtonRecursionErrorBounds";

    public DocumentDefinition Create()
    {
        Formula vB = F.Id("B");
        Formula vc = F.Id("c");
        Formula vd = F.Id("d");
        Formula ve = F.Id("e");
        Formula vh = F.Id("h");
        Formula vk = F.Id("k");
        Formula vm = F.Id("m");
        Formula vp = F.Id("p");
        Formula vq = F.Id("q");
        Formula vunit = F.Id("unit");
        Formula vx = F.Id("x");
        Formula vy = F.Id("y");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The coefficients and values that the recursion of Newton gives for reported power sums have error bounds computed from the report, and these bounds are attained in every degree.",
            H("Error bounds for the recursion from power sums to coefficients"),
            Blocks(
                Paragraph(Text("newton(d, p, c) says that c(0) = 1 and that k c(k) = -(p(0) c(k-1) + ... + p(k-1) c(0)) for every k from 1 to d. So c consists of the coefficients of the monic polynomial whose roots have the power sums p. majorant(d, e, B) says that B(0) = 1 and that k B(k) is at least e(0) B(k-1) + ... + e(k-1) B(0) for every k from 1 to d, and exact(d, e, B) that equality holds.")),
                Paragraph(Text("bound(B, m, k) = B(1) m(k-1) + ... + B(k) m(0). near(f, g, e) says that the absolute value of f(i) - g(i) is at most e(i) for i < d, and size(h, m) that the absolute value of h(i) is at most m(i) for i < d. poly(c, x) is the value at x of the polynomial with the coefficients c, leading one first, up to the index d. unit is the sequence 1, 0, 0, and so on.")),
                Paragraph(Text("All numbers are integers. A rational report is covered after multiplying every power sum of order k (the term with index k-1), every coefficient with index k and their bounds by the k-th power of a common denominator, and the points x and y by that denominator. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("coefficient-error-bound", "coefficient_error_bound", "The error of each coefficient",
                    All(Vars(vd, vp, vq, vc, vh, ve, vB, vm), If(And(C("newton", vd, vp, vc),
                        C("newton", vd, vq, vh), C("majorant", vd, ve, vB), C("near", vp, vq, ve),
                        C("size", vh, vm)), All(vk, If(Le(vk, vd), Le(Abs(Minus(C("c", vk), C("h",
                        vk))), C("bound", vB, vm, vk)))))),
                    "The coefficients c belong to the exact power sums p, and h is computed from the report q.",
                    "This is Omega.NewtonErrorBounds.coefficient_error."),
                Law("value-error-bound", "value_error_bound", "The error of the value",
                    All(Vars(vd, vp, vq, vc, vh, ve, vB, vm, vx, vy), If(And(C("newton", vd, vp,
                        vc), C("newton", vd, vq, vh), C("majorant", vd, ve, vB), C("near", vp, vq, ve),
                        C("size", vh, vm), Le(Abs(vx), vy)), Le(Abs(Minus(C("poly", vc, vx), C("poly",
                        vh, vx))), C("poly", C("bound", vB, vm), vy)))),
                    "The bound is the value of a polynomial with the coefficient bounds as coefficients.",
                    "This is Omega.NewtonErrorBounds.value_error."),
                Law("first-two-bounds", "first_two_bounds", "The first two bounds",
                    All(Vars(ve, vB, vm), If(And(Eq(C("B", D(0)), D(1)), Eq(C("m", D(0)), D(1)),
                        C("exact", D(2), ve, vB)), And(Eq(C("bound", vB, vm, D(1)), C("e", D(0))),
                        Eq(C("bound", vB, vm, D(2)), Plus(Times(C("m", D(1)), C("e", D(0))), C("B",
                        D(2)))), Eq(Times(D(2), C("B", D(2))), Plus(Pow(C("e", D(0)), D(2)), C("e",
                        D(1))))))),
                    "The square of the first error belongs to the second bound.",
                    "This is Omega.NewtonErrorBounds.first_bounds."),
                Law("coefficient-bounds-attained", "coefficient_bounds_attained", "The bounds are attained in every degree",
                    All(Vars(vd, ve, vB), If(And(Eq(C("B", D(0)), D(1)), C("exact", vd, ve, vB)),
                        And(C("newton", vd, Neg(ve), vB), C("newton", vd, D(0), vunit), All(vk,
                        Eq(Minus(C("B", vk), C("unit", vk)), C("bound", vB, vunit, vk)))))),
                    "The report is zero and the exact power sums are the numbers -e(i). If all e(i) are nonnegative, this pair satisfies the assumptions of the first theorem, so the bounds cannot be lowered.",
                    "This is Omega.NewtonErrorBounds.bounds_attained."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula Abs(Formula body) => new Formula.Absolute(body);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
