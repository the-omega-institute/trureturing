using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class SemiringJetSubstitutionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution";

    public DocumentDefinition Create()
    {
        Formula n = F.Id("n"), k = F.Id("k"), i = F.Id("i"), j = F.Id("j"), a = F.Id("a"), b = F.Id("b");
        Formula c = F.Id("c"), d = F.Id("d"), p = F.Id("p"), x = F.Id("x"), r = F.Id("r"), eta = F.Id("eta");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Jets of every order over any commutative semiring, and the coefficients obtained by substituting a jet into a polynomial, expressed by divided-power derivatives.",
            H("Substituting a jet into a polynomial over a commutative semiring"),
            Blocks(
                Paragraph(Text("The coefficients lie in a commutative semiring, so nothing is subtracted or divided. The semiring is given by its operations and a relation that plays the part of equality and up to which the laws hold. The natural numbers are an example.")),
                Paragraph(Text("A jet of order n is an expression a₀ + a₁η + … + aₙηⁿ with η to the power n + 1 equal to zero, and coeff(a, k) is its coefficient of degree k. For a polynomial p the divided-power derivative D(k, p) sends c Xᵐ to binomial(m, k) c X to the power m − k, term by term.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("semiring-jets-laws", "jet_semiring", "The jets form a commutative semiring",
                    And(C("CommutativeSemiring", C("Jets", n)), All(Vars(c, d), And(Eq(C("const", Plus(c, d)), Plus(C("const", c), C("const", d))), Eq(C("const", Times(c, d)), Times(C("const", c), C("const", d))))), All(Vars(a, b, k), Eq(C("coeff", Times(a, b), k), Sum(i, k, Times(C("coeff", a, i), C("coeff", b, Minus(k, i))))))),
                    "Here const(c) is the constant c read as a jet. The embedding also sends zero to zero and one to one.",
                    "The clauses are Omega.SemiringJet.jetsLaws, const_isHom and mul_apply_eq_sum."),
                Law("semiring-jets-increment", "increment_substitution", "Substituting the increment",
                    All(Vars(n, k, p), If(Le(k, n), And(Eq(C("coeff", C("p", eta), k), C("coeff", p, k)), All(Vars(x), Eq(C("coeff", C("p", Plus(x, eta)), k), C("eval", C("D", k, p), x)))))),
                    "The values p(η) and p(x + η) are computed in the jets of order n, and eval(q, x) is the value of the polynomial q at x.",
                    "The clauses are Omega.SemiringJet.aeval_increment and aeval_add_increment."),
                Law("semiring-jets-substitution", "jet_substitution_iff", "Substituting an arbitrary jet",
                    All(Vars(n, d), Same(All(Vars(p, r, k), If(Le(k, n), Eq(C("coeff", C("p", Plus(r, d)), k), Sum(j, k, Times(C("eval", C("D", j, p), r), C("coeff", Pow(d, j), k)))))), Eq(C("coeff", d, D(0)), D(0)))),
                    "On the left d is one fixed jet, and p and r run through all polynomials and all coefficients. So the condition on the constant coefficient of d cannot be dropped.",
                    "This is Omega.SemiringJet.aeval_jet_iff."),
                Law("semiring-jets-order-two", "order_two_substitution", "The case of order two",
                    All(Vars(p, r, d), If(Eq(Sub(d, D(0)), D(0)), And(Eq(C("coeff", C("p", Plus(r, d)), D(0)), C("eval", p, r)), Eq(C("coeff", C("p", Plus(r, d)), D(1)), Times(C("eval", C("D", D(1), p), r), Sub(d, D(1)))), Eq(C("coeff", C("p", Plus(r, d)), D(2)), Plus(Times(C("eval", C("D", D(1), p), r), Sub(d, D(2))), Times(C("eval", C("D", D(2), p), r), Pow(Sub(d, D(1)), D(2)))))))),
                    "The value p(r + d) is computed in the jets of order two.",
                    "This is Omega.SemiringJet.aeval_jet_order_two."),
                Law("semiring-jets-second-order", "order_two_jets_are_second_order_jets", "The jets of order two over a commutative ring",
                    And(All(Vars(a, b), Same(Eq(a, b), Eq(C("truncate", a), C("truncate", b)))), All(Vars(c), Some(Vars(a), Eq(C("truncate", a), c))), All(Vars(c), Eq(C("truncate", C("const", c)), C("const", c))), Eq(C("truncate", eta), eta), All(Vars(a, b), And(Eq(C("truncate", Plus(a, b)), Plus(C("truncate", a), C("truncate", b))), Eq(C("truncate", Times(a, b)), Times(C("truncate", a), C("truncate", b)))))),
                    "Here the coefficients lie in a commutative ring, and truncate keeps the coefficients of the degrees zero, one and two. Its values are the second-order jets a₀ + a₁η + a₂η² of the module on second-order jet rings.",
                    "The clauses are Omega.SemiringJet.truncate_equivalent_iff, exists_truncate_eq, truncate_const, truncate_eta, truncate_add and truncate_mul."))));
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
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula Sub(Formula body, Formula index) => new Formula.Subscript(body, index);
    private static Formula Sum(Formula index, Formula last, Formula body) =>
        Grp(Seq(F.Sum, Underscore, Grp(Seq(index, F.Le, Sp, last)), Sp, body));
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
