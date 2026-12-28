using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class UnitDiagonalPairFormDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/UnitDiagonalPairForm";

    public DocumentDefinition Create()
    {
        Formula x = F.Id("x"), y = F.Id("y"), s = F.Id("s"), t = F.Id("t");
        return DocumentDefinition.Create(ScribeNode.Create(
            "For a symmetric rational function of pairs with value one on the diagonal, the form of two points is nonnegative at all weights exactly when the value of the pair lies between minus one and one.",
            H("The form of two points with unit diagonal"),
            Blocks(
                Paragraph(Text("K assigns an exact rational number to each pair of points. For rational weights s and t the two-point form is form(x, y, s, t) = s² K(x, x) + s t K(x, y) + t s K(y, x) + t² K(y, y). Rational numbers are finite ratios compared by value.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("reading-le-one-iff", "reading_le_one_iff", "The upper bound from one pair of weights",
                    All(Vars(x, y), If(And(Eq(C("K", x, x), D(1)), Eq(C("K", y, y), D(1)), Eq(C("K", x, y), C("K", y, x))), Same(Le(C("K", x, y), D(1)), Le(D(0), C("form", x, y, D(1), Neg(D(1))))))),
                    "With weights 1 and −1 the form is 2 − 2 K(x, y). No larger family of points and no larger matrix is needed.",
                    "This is Omega.FiniteRatio.kappa_le_one_iff."),
                Law("form-nonnegative-iff", "form_nonnegative_iff", "All two-point forms are nonnegative exactly between minus one and one",
                    All(Vars(x, y), If(And(Eq(C("K", x, x), D(1)), Eq(C("K", y, y), D(1)), Eq(C("K", x, y), C("K", y, x))), Same(All(Vars(s, t), Le(D(0), C("form", x, y, s, t))), And(Le(Neg(D(1)), C("K", x, y)), Le(C("K", x, y), D(1)))))),
                    "The two bounds come from the weights 1, 1 and 1, −1.",
                    "This is Omega.FiniteRatio.pairForm_nonneg_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Neg(Formula term) => Seq(F.Minus, term);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
