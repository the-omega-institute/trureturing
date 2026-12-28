using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class IntegerWeightGramDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/IntegerWeightGram";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), p = F.Id("p"), q = F.Id("q"), h = F.Id("h"), B = F.Id("B");
        Formula d = F.Id("d"), x = F.Id("x"), y = F.Id("y"), P = F.Id("P"), Q = F.Id("Q");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Exact criteria over any linearly ordered commutative ring for the form (p + q)² + h² + 2 h (p a + q b) to be nonnegative at all integer weights within given bounds.",
            H("Bounded integer weights for two readings"),
            Blocks(
                Paragraph(Text("The readings a, b, x and y and the difference d lie in an ordered ring. The weights p, q and h and the bounds B, P and Q are integers, and an integer is also read as an element of the ring.")),
                Paragraph(Text("Three points with the entry 1 between the first two and the two readings between these points and the third one have the form (p + q)² + h² + 2h(pa + qb) at the weights p, q, h.")),
                Paragraph(Text("An ordered ring means a linearly ordered commutative ring. It is given by its operations, a relation that plays the part of equality and up to which the laws hold, and an order. The integers and the exact finite ratios, compared by value, are examples.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("integer-weights-equal-bound", "equal_bound_iff", "One bound for all three weights",
                    All(Vars(B, a, b), If(Lt(D(0), B), Same(All(Vars(p, q, h), If(And(Le(Abs(p), B), Le(Abs(q), B), Le(Abs(h), B)), Le(D(0), Plus(Plus(Pow(Plus(p, q), D(2)), Pow(h, D(2))), Times(Times(D(2), h), Plus(Times(p, a), Times(q, b))))))), And(Le(Times(Times(D(2), B), Abs(Minus(a, b))), D(1)), Le(Times(B, Abs(Minus(a, b))), Minus(D(1), C("min", a, b))), Le(Times(B, Abs(Minus(a, b))), Plus(D(1), C("max", a, b))))))),
                    "The absolute value, the minimum and the maximum are taken in the ordered ring.",
                    "This is Omega.OrderedRingOps.integer_gram_nonneg_iff."),
                Law("integer-weights-possible-differences", "equal_bound_difference_iff", "The differences that remain possible",
                    All(Vars(B, d), If(Lt(D(0), B), Same(Some(Vars(a, b), And(Le(D(0), a), Le(a, D(1)), Le(D(0), b), Le(b, D(1)), Eq(Abs(Minus(a, b)), d), All(Vars(p, q, h), If(And(Le(Abs(p), B), Le(Abs(q), B), Le(Abs(h), B)), Le(D(0), Plus(Plus(Pow(Plus(p, q), D(2)), Pow(h, D(2))), Times(Times(D(2), h), Plus(Times(p, a), Times(q, b))))))))), And(Le(D(0), d), Le(Times(Times(D(2), B), d), D(1)))))),
                    "Every difference allowed by the bound occurs for two readings between zero and one.",
                    "This is Omega.OrderedRingOps.exists_integer_gram_gap_iff."),
                Law("integer-weights-separate-bounds", "separate_bounds_iff", "A separate bound for each reading",
                    All(Vars(P, Q, x, y), If(And(Le(D(0), P), Le(D(0), Q), Le(D(1), Plus(P, Q)), Le(y, x)), Same(All(Vars(p, q, h), If(And(Le(Abs(p), P), Le(Abs(q), Q)), Le(D(0), Plus(Plus(Pow(Plus(p, q), D(2)), Pow(h, D(2))), Times(Times(D(2), h), Plus(Times(p, x), Times(q, y))))))), And(Le(Times(Times(D(2), C("min", P, Q)), Minus(x, y)), D(1)), Le(Times(C("min", P, Plus(Q, D(1))), Minus(x, y)), Minus(D(1), y)), Le(Times(C("min", Q, Plus(P, D(1))), Minus(x, y)), Plus(D(1), x)))))),
                    "The weight h has no bound. One of the two bounds P and Q may be zero.",
                    "This is Omega.OrderedRingOps.integer_gram_unequal_cap_nonneg_iff."))));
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
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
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
