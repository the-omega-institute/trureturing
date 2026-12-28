using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class NonnegativeReadingContrastDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/NonnegativeReadingContrast";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), e = F.Id("e"), s = F.Id("s"), r = F.Id("r");
        Formula d = F.Id("d"), t = F.Id("t"), q = F.Id("q"), x = F.Id("x"), y = F.Id("y"), z = F.Id("z");
        Formula w = F.Id("w"), v = F.Id("v");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The exact range of the difference of two nonnegative entries in a normalized form on three points, and in a form on five points with two transported points.",
            H("The largest difference of two nonnegative readings"),
            Blocks(
                Paragraph(Text("The form on three points has diagonal entries one, the entry r between the first two points and the readings a and b between these points and the third one.")),
                Paragraph(Text("The form on five points adds two transported points. In the order x, y, z, w, v the rows of its matrix are (1, t, a, b, e), (t, 1, b, c, a), (a, b, 1, t, t), (b, c, t, 1, s) and (e, a, t, s, 1), and five(x, y, z, w, v) is its value at these weights.")),
                Paragraph(Text("An ordered ring means a linearly ordered commutative ring. It is given by its operations, a relation that plays the part of equality and up to which the laws hold, and an order. The integers and the exact finite ratios, compared by value, are examples.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("three-point-contrast", "three_point_contrast_iff", "Three points over an ordered ring",
                    All(Vars(r, d), Same(Some(Vars(a, b), And(Le(D(0), a), Le(D(0), b), Eq(Minus(a, b), d), All(Vars(x, y, z), Le(D(0), Plus(Plus(Plus(Pow(x, D(2)), Pow(y, D(2))), Pow(z, D(2))), Times(D(2), Plus(Plus(Times(Times(r, x), y), Times(Times(a, x), z)), Times(Times(b, y), z)))))))), Le(Plus(Pow(r, D(2)), Pow(d, D(2))), D(1)))),
                    "The sign of r is arbitrary, and no division is used.",
                    "This is Omega.OrderedRingOps.exists_nonnegative_readings_iff."),
                Law("five-point-contrast-ordered-field", "five_point_contrast_iff_of_inverses", "Five points over an ordered field",
                    All(Vars(t, d, q), If(And(Le(D(0), t), Eq(q, Pow(d, D(2)))), Same(Some(Vars(a, b, c, e, s), And(Le(D(0), a), Le(D(0), b), Le(D(0), c), Le(D(0), e), Le(D(0), s), Eq(Minus(a, b), d), All(Vars(x, y, z, w, v), Le(D(0), C("five", x, y, z, w, v))))), And(If(Le(Times(D(2), t), D(1)), Le(q, Pow(Minus(D(1), Pow(t, D(2))), D(2)))), If(And(Lt(D(1), Times(D(2), t)), Le(Pow(Minus(Times(D(2), t), D(1)), D(2)), Times(D(4), Minus(D(1), Pow(t, D(2)))))), Le(Times(D(1, 6), q), Pow(Minus(D(5), Times(D(4), t)), D(2)))), If(And(Lt(D(1), Times(D(2), t)), Lt(Times(D(4), Minus(D(1), Pow(t, D(2)))), Pow(Minus(Times(D(2), t), D(1)), D(2)))), Le(q, Times(Pow(Minus(Times(D(2), t), D(1)), D(2)), Minus(D(1), Pow(t, D(2)))))))))),
                    "Here every positive element of the ordered ring is assumed to have an inverse. The bound is written without denominators. For t > 1 neither side holds.",
                    "This is Omega.OrderedRingOps.exists_transported_readings_iff_cap."),
                Law("five-point-contrast-rational", "five_point_contrast_iff", "Five points over the rational numbers",
                    All(Vars(t, d), If(Le(D(0), t), Same(Some(Vars(a, b, c, e, s), And(Le(D(0), a), Le(D(0), b), Le(D(0), c), Le(D(0), e), Le(D(0), s), Eq(Minus(a, b), d), All(Vars(x, y, z, w, v), Le(D(0), C("five", x, y, z, w, v))))), And(If(Le(t, Over(D(1), D(2))), Le(Pow(d, D(2)), Pow(Minus(D(1), Pow(t, D(2))), D(2)))), If(And(Lt(Over(D(1), D(2)), t), Le(Pow(Minus(t, Over(D(1), D(2))), D(2)), Minus(D(1), Pow(t, D(2))))), Le(Pow(d, D(2)), Pow(Minus(Over(D(5), D(4)), t), D(2)))), If(And(Lt(Over(D(1), D(2)), t), Lt(Minus(D(1), Pow(t, D(2))), Pow(Minus(t, Over(D(1), D(2))), D(2)))), Le(Pow(d, D(2)), Times(Pow(Minus(Times(D(2), t), D(1)), D(2)), Minus(D(1), Pow(t, D(2)))))))))),
                    "All quantities are rational numbers. The bound t ≤ 1 is not assumed, and for t > 1 neither side holds.",
                    "This is Omega.FiniteRatio.exists_transported_readings_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
