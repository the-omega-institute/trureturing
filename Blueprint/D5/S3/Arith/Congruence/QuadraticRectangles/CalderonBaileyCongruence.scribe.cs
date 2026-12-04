using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Congruence.QuadraticRectangles;

internal sealed class CalderonBaileyCongruenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rectangular ratio over an inert quadratic order satisfies Calderon's one-digit Bailey congruence.",
        H("Calderon's Rectangular Bailey Congruence"),
        Blocks(Describe.Lean(DescribeId.Create("calderon-conjecture-65"),
            DeclarationHandle.Create("D5/S3/Arith/Congruence/QuadraticRectangles/CalderonBaileyCongruence.conjecture65"),
            H("Conjecture 6.5"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/QuadraticForms/calderon2026rectangular")),
            Blocks(
                Paragraph(Text("The source fixes integers T and N and a prime p > 5 with negative discriminant T² − 4N, p not dividing the discriminant, and Legendre symbol −1. Each occurrence of sourceRatio is the full quotient in equation (6.2). The three equalities identify its lifts into the integral order. Divisibility by p is in that order, so the difference equals p times an element of the order.")),
                Paragraph(Text("The two strip evaluations are Calderon's equations (6.4) and (6.5). The residue of a digit-extended rectangle's unit product is the product of a complete-block term, two strip terms and a digit corner. The complete-block product is −1. The vertical and horizontal strip products use the factorials of the respective upper digits. Subtracting nested digits in the five-rectangle identity gives the ordinary binomial factors with exponents D and C.")),
                Paragraph(Text("The proof extracts the simultaneous coordinate multiples of p and cancels the coarse denominator factors and powers of p in the integral order before reduction. This leaves the whole coarse ratio as a factor, including when its residue is zero. The proof allows equal endpoints in either coordinate and both digits. A strip or corner of zero width has product one.")),
                Paragraph(Text("Issue #37209 records the prior full settlement. This formalization independently verifies that settlement using the same coordinate order, field embedding and rectangle integrality as the adjacent-scale congruence."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula a = V("A"), b = V("B"), c = V("C"), d = V("D");
        Formula alpha = V("alpha"), beta = V("beta"), gamma = V("gamma"), delta = V("delta");
        Formula large = V("large"), coarse = V("coarse"), digit = V("digit");
        Formula product = Mul(Mul(Mul(coarse, digit),
            new Formula.Power(Call("castR", Call("choose", alpha, gamma)), d)),
            new Formula.Power(Call("castR", Call("choose", beta, delta)), c));
        Formula bounds = And(Le(Num(1), c), And(Le(Num(1), d), And(Le(c, a), And(Le(d, b),
            And(Le(Num(1), gamma), And(Le(Num(1), delta), And(Le(gamma, alpha), And(Le(delta, beta),
            And(Lt(alpha, P), Lt(beta, P))))))))));
        Formula result = Exists("large", Order, Exists("coarse", Order, Exists("digit", Order,
            And(Eq(Ratio(Extend(a, alpha), Extend(b, beta), Extend(c, gamma), Extend(d, delta)), IntoOrder(large)),
            And(Eq(Ratio(a, b, c, d), IntoOrder(coarse)),
            And(Eq(Ratio(alpha, beta, gamma, delta), IntoOrder(digit)),
                new Formula.Relation(Call("castR", P), FormulaRelationOperator.Divides,
                    Parenthesized(new Formula.Binary(large, FormulaBinaryOperator.Subtract, product)))))))));
        Formula body = Logic(bounds, FormulaLogicOperator.Implies, result);
        foreach (string parameter in new[] { "delta", "gamma", "beta", "alpha", "D", "C", "B", "A" })
            body = All(parameter, Nat, body);
        return All("p", Nat, Seq(OpenBracket, Call("Fact", Call("Prime", P)), CloseBracket, Comma, Sp,
            All("T", new Formula.Integers(), All("N", new Formula.Integers(),
                Seq(OpenBracket, Call("Fact", Call("Admissible", P, V("T"), V("N"))), CloseBracket, Comma, Sp, body)))));
    }

    private static Formula Ratio(Formula a, Formula b, Formula c, Formula d) =>
        Call("sourceRatio", P, V("T"), V("N"), a, b, c, d);
    private static Formula IntoOrder(Formula value) => Call("intoK", P, V("T"), V("N"), value);
    private static Formula Extend(Formula coarse, Formula digit) =>
        new Formula.Binary(Mul(P, coarse), FormulaBinaryOperator.Add, digit);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula And(Formula a, Formula b) => Logic(a, FormulaLogicOperator.And, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
        new Formula.Logic(Parenthesized(a), op, Parenthesized(b));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [..args]);
    private static Formula V(string name) => F.Id(name);
    private static Formula P => V("p");
    private static Formula Nat => new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
    private static Formula Order => Call("R", P, V("T"), V("N"));
}
