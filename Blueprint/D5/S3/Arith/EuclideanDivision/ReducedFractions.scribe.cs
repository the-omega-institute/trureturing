using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.EuclideanDivision;

internal sealed class ReducedFractionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/EuclideanDivision/ReducedFractions";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula m = F.Id("m");
        Formula n = F.Id("n");
        Formula q = F.Id("q");
        Formula r = F.Id("r");
        Formula s = F.Id("s");
        Formula big = F.Id("D");
        Formula g = F.Id("g");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Lowest terms by the greatest common divisor, and square roots that are no fraction.",
            H("Fractions in lowest terms and squares of fractions"),
            Blocks(
                Paragraph(Text("Fractions occur in denominator-cleared form: a/b and s/r agree when ar = sb. All letters stand for natural numbers, except that n and m in the second theorem are integers. The quotient quot(r, g) rounds down; wherever it occurs here the division is exact.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("reduced-denominator-iff", "reduced_denominator_iff", "The denominator in lowest terms",
                    All(Vars(s, r, b), If(Lt(D(0), r), Same(Some(a, And(Lt(D(0), b), Eq(C("gcd", a, b), D(1)), Eq(Times(a, r), Times(s, b)))),
                        Eq(b, C("quot", r, C("gcd", s, r)))))),
                    "The equivalence says that a form of s/r in lowest terms exists and that every such form has the same denominator r/gcd(s, r).",
                    "This is Omega.Arithmetic.reduced_den_iff."),
                Law("signed-reduced-form-iff", "signed_reduced_form_iff", "The form in lowest terms of a signed ratio",
                    All(Vars(n, m, r, b, g), If(And(Lt(D(0), r), Eq(C("gcd", Abs(m), b), D(1)), Eq(g, C("gcd", Abs(n), r))),
                        Same(Eq(Times(m, r), Times(n, b)), And(Eq(b, C("quot", r, g)), Eq(Times(m, g), n))))),
                    "Here n and m are integers, and g is the greatest common divisor of the absolute value of n and r.",
                    "This is Omega.Arithmetic.int_same_ratio_iff_reduced."),
                Law("nonsquare-iff-no-fraction", "nonsquare_iff_no_fraction", "A number is no square exactly when its root is no fraction",
                    And(All(big, Same(All(q, new Formula.Relation(Pow(q, D(2)), FormulaRelationOperator.NotEqual, big)), All(Vars(m, n), If(Eq(Pow(m, D(2)), Times(big, Pow(n, D(2)))), Eq(n, D(0)))))),
                        All(Vars(m, n), If(Eq(Pow(m, D(2)), Times(D(2), Pow(n, D(2)))), Eq(n, D(0))))),
                    "The second clause is the case D = 2. It says that no fraction has square 2.",
                    "These are Omega.Arithmetic.nonsquare_iff and eq_zero_of_square_eq_two_mul_square."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Abs(Formula body) => new Formula.Absolute(body);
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
