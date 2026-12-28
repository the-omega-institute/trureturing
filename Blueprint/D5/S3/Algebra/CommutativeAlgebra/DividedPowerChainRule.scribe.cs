using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class DividedPowerChainRuleDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/CommutativeAlgebra/DividedPowerChainRule";

    public DocumentDefinition Create()
    {
        Formula i = F.Id("i"), j = F.Id("j"), k = F.Id("k"), p = F.Id("p"), q = F.Id("q");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The coefficients of divided-power derivatives over any commutative semiring, and the chain rule of every order for the composite of two polynomials without division by factorials.",
            H("The chain rule for divided-power derivatives"),
            Blocks(
                Paragraph(Text("The coefficients lie in a commutative semiring, so nothing is subtracted or divided. The semiring is given by its operations and a relation that plays the part of equality and up to which the laws hold. The natural numbers are an example.")),
                Paragraph(Text("For a polynomial p, coeff(p, i) is the coefficient of degree i and D(k, p) the divided-power derivative of order k. The composite comp(p, q) is p(q(X)). The characteristic is arbitrary, and no factorial is divided out.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("divided-power-coefficients", "derivative_coefficients", "The coefficients of a divided-power derivative",
                    And(All(Vars(k, p, i), Eq(C("coeff", C("D", k, p), i), Times(C("binomial", Plus(i, k), k), C("coeff", p, Plus(i, k))))), All(Vars(p), Eq(C("D", D(0), p), p)), All(Vars(k, p, q), If(Eq(p, q), Eq(C("D", k, p), C("D", k, q))))),
                    "Two lists of coefficients give the same polynomial when they agree in every degree. The last clause says that the derivative depends only on the polynomial.",
                    "The clauses are Omega.CoeffList.coeff_hasse, hasse_zero and hasse_congr."),
                Law("divided-power-chain-rule", "chain_rule", "The chain rule of every order",
                    All(Vars(p, q, k), Eq(C("D", k, C("comp", p, q)), Sum(j, k, Times(C("comp", C("D", j, p), q), C("coeff", Pow(C("increment", q, k), j), k))))),
                    "Here increment(q, k) is the polynomial D(1, q)T + D(2, q)T² + … + D(k, q)Tᵏ in a new variable T, and the last factor is the coefficient of Tᵏ in its power of order j.",
                    "This is Omega.CoeffList.hasse_comp_eq_sum."),
                Law("divided-power-chain-rule-low-orders", "chain_rule_low_orders", "The orders one, two and three",
                    All(Vars(p, q), And(Eq(C("D", D(1), C("comp", p, q)), Times(C("comp", C("D", D(1), p), q), C("D", D(1), q))), Eq(C("D", D(2), C("comp", p, q)), Plus(Times(C("comp", C("D", D(1), p), q), C("D", D(2), q)), Times(C("comp", C("D", D(2), p), q), Pow(C("D", D(1), q), D(2))))), Eq(C("D", D(3), C("comp", p, q)), Plus(Plus(Times(C("comp", C("D", D(1), p), q), C("D", D(3), q)), Times(Times(Times(D(2), C("comp", C("D", D(2), p), q)), C("D", D(1), q)), C("D", D(2), q))), Times(C("comp", C("D", D(3), p), q), Pow(C("D", D(1), q), D(3))))))),
                    "The factor two in order three counts the two sums 1 + 2 and 2 + 1.",
                    "The clauses are Omega.CoeffList.hasse_comp_one, hasse_comp_two and hasse_comp_three."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula Sum(Formula index, Formula last, Formula body) =>
        Grp(Seq(F.Sum, Underscore, Grp(Seq(index, F.Le, Sp, last)), Sp, body));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
