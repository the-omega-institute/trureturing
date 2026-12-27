using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class OrderedRingBinaryFormDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/OrderedRingBinaryForm";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), x = F.Id("x"), y = F.Id("y");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Exact criteria over any linearly ordered commutative ring for a binary quadratic form to be nonnegative everywhere, by the discriminant and by the coefficients.",
            H("Nonnegative quadratic forms in two variables over an ordered ring"),
            Blocks(
                Paragraph(Text("The coefficients a, b, c and the variables x, y lie in an ordered ring. No division is used. The middle coefficient is b, so the discriminant is b² − 4ac.")),
                Paragraph(Text("An ordered ring means a linearly ordered commutative ring. It is given by its operations, a relation that plays the part of equality and up to which the laws hold, and an order. The integers and the exact finite ratios, compared by value, are examples.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("ordered-ring-form-discriminant", "nonnegative_iff_discriminant", "The discriminant criterion",
                    All(Vars(a, b, c), If(Lt(D(0), a), Same(All(Vars(x, y), Le(D(0), Plus(Plus(Times(a, Pow(x, D(2))), Times(Times(b, x), y)), Times(c, Pow(y, D(2)))))), Le(Minus(Pow(b, D(2)), Times(Times(D(4), a), c)), D(0))))),
                    "Only the coefficient a is assumed to be positive.",
                    "The two directions are Omega.OrderedRingOps.discrim_le_zero_of_nonneg and nonneg_of_discrim_le_zero."),
                Law("ordered-ring-form-coefficients", "nonnegative_iff_coefficients", "The criterion for arbitrary coefficients",
                    All(Vars(a, b, c), Same(All(Vars(x, y), Le(D(0), Plus(Plus(Times(a, Pow(x, D(2))), Times(Times(b, x), y)), Times(c, Pow(y, D(2)))))), And(Le(D(0), a), Le(D(0), c), Le(Pow(b, D(2)), Times(Times(D(4), a), c))))),
                    "For a = 0 the last condition says b² ≤ 0, so b = 0.",
                    "This is Omega.OrderedRingOps.binaryForm_nonneg_iff."))));
    }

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
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
