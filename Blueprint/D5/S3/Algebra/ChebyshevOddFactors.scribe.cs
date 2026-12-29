using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class ChebyshevOddFactorsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/ChebyshevOddFactors";

    public DocumentDefinition Create()
    {
        Formula m = F.Id("m"), x = F.Id("x");
        Formula plus = Plus(x, D(1)), minus = Minus(x, D(1));
        Formula last = C("U", m, x), before = C("U", Minus(m, D(1)), x);
        Formula four = Times(D(4), Sq(x)), two = Times(D(2), x);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Over every commutative ring, an odd Chebyshev polynomial plus or minus one is a linear factor times a square.",
            H("Square factors of odd Chebyshev polynomials"),
            Blocks(
                Paragraph(Text("T(n, x) and U(n, x) are the values at x of the Chebyshev polynomials of the first and second kind of degree n, with U(−1, x) = 0. The value x lies in any commutative ring: a type with operations and a congruence relation up to which the ring laws hold.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("odd-square-factors", "odd_square_factors", "Every odd degree",
                    All(Vars(x, m), And(Eq(Plus(C("T", Plus(Times(D(2), m), D(1)), x), D(1)), Times(Paren(plus), Sq(Paren(Minus(last, before))))), Eq(Minus(C("T", Plus(Times(D(2), m), D(1)), x), D(1)), Times(Paren(minus), Sq(Paren(Plus(last, before))))))),
                    "This is Omega.Chebyshev.T_odd_add_one together with Omega.Chebyshev.T_odd_sub_one."),
                Law("fifth-square-factors", "fifth_square_factors", "Degree five",
                    All(x, And(Eq(Plus(C("T", D(5), x), D(1)), Times(Paren(plus), Sq(Paren(Minus(Minus(four, two), D(1)))))), Eq(Minus(C("T", D(5), x), D(1)), Times(Paren(minus), Sq(Paren(Minus(Plus(four, two), D(1)))))))),
                    "This is the case m = 2 with the polynomials of the second kind written out.",
                    "This is Omega.Chebyshev.T_five_add_one together with Omega.Chebyshev.T_five_sub_one."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
