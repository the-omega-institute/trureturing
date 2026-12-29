using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class QuadraticFieldCriterionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/QuadraticFieldCriterion";

    public DocumentDefinition Create()
    {
        Formula b = F.Id("b"), c = F.Id("c"), k = F.Id("k"), n = F.Id("n"), p = F.Id("p"), q = F.Id("q"), s = F.Id("s"), t = F.Id("t"), w = F.Id("w"), z = F.Id("z");
        Formula delta = Paren(Plus(Sq(b), Times(D(4), c)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The algebra generated over the rational numbers by a root of t² = b t + c is a field exactly when b² + 4 c is not the square of a rational number.",
            H("When a quadratic algebra is a field"),
            Blocks(
                Paragraph(Text("An element of the algebra is a pair of scalars, written z = p + q t, where t² = b t + c. Its trace is 2 p + b q, its norm is N(z) = p² + b p q − c q², and the discriminant is b² + 4 c. Elements are compared coordinate by coordinate.")),
                Paragraph(Text("The first theorem holds over every commutative ring: a type with operations and a congruence relation up to which the ring laws hold. In the others the scalars are rational numbers, given as exact finite ratios compared by value.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("four-mul-norm", "four_mul_norm", "Completing the square in the norm",
                    All(Vars(b, c, p, q), Eq(Times(D(4), C("N", Plus(p, Times(q, t)))), Minus(Sq(Paren(Plus(Times(D(2), p), Times(b, q)))), Times(delta, Sq(q))))),
                    "This is Omega.QuadPoly.four_mul_norm."),
                Law("norm-nonzero-iff-nonsquare", "norm_nonzero_iff_nonsquare", "The norm vanishes only at zero",
                    All(Vars(b, c), Same(All(z, If(Ne(z, D(0)), Ne(C("N", z), D(0)))), All(s, Ne(Sq(s), delta)))),
                    "If s² is the discriminant, the element (s − b)/2 + t is nonzero and has norm zero.",
                    "This is Omega.QuadPoly.norm_ne_zero_iff_nonsquare."),
                Law("inverses-iff-nonsquare", "inverses_iff_nonsquare", "Every nonzero element has an inverse",
                    All(Vars(b, c), Same(All(z, If(Ne(z, D(0)), Some(w, Eq(Times(z, w), D(1))))), All(s, Ne(Sq(s), delta)))),
                    "The other field laws hold in every quadratic algebra, so the condition on the right decides whether the algebra is a field.",
                    "This is Omega.QuadPoly.exists_inverse_iff_nonsquare."),
                Law("between-squares-not-rational-square", "between_squares_not_rational_square", "Numbers between consecutive squares",
                    All(Vars(n, k, s), If(And(Lt(Sq(k), n), Lt(n, Sq(Paren(Plus(k, D(1)))))), Ne(Sq(s), n))),
                    "Here n and k are natural numbers and s is rational. For k = 2 the theorem covers 5 and 8, the discriminants of t² = t + 1 and t² = 2.",
                    "This is Omega.Arithmetic.not_rational_square."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Sq(Formula term) => new Formula.Power(term, D(2));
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
