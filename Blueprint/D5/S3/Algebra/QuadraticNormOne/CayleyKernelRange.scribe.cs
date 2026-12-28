using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.QuadraticNormOne;

internal sealed class CayleyKernelRangeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/QuadraticNormOne/CayleyKernelRange";

    public DocumentDefinition Create()
    {
        Formula z = F.Id("z"), w = F.Id("w"), s = F.Id("s"), b = F.Id("b"), c = F.Id("c");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The kernel and the range of the quotient of an element by its conjugate in a quadratic algebra over any field with decidable zero, for every discriminant and every characteristic.",
            H("Kernel and range of the Cayley map for every discriminant"),
            Blocks(
                Paragraph(Text("The elements of the algebra are z = x + yt with t² = bt + c. The conjugate conj(z) is x + by − yt, the norm N(z) is x² + bxy − cy² and the discriminant is b² + 4c. The discriminant may be zero and the characteristic is arbitrary.")),
                Paragraph(Text("The coefficients lie in a field, which is given by its operations and a relation that plays the part of equality. Nothing is said about the inverse of zero. Every element of the field is assumed to be zero or not zero.")),
                Paragraph(Text("The Cayley map sends z to cay(z) = z²/N(z), which is z/conj(z) for every invertible z.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("quadratic-cayley-kernel", "kernel_iff", "The kernel",
                    And(All(Vars(z), If(C("invertible", z), Same(Eq(C("cay", z), D(1)), Or(Some(Vars(s), And(Ne(s, D(0)), Eq(z, s))), And(Eq(D(2), D(0)), Eq(b, D(0))))))), Same(All(Vars(z), If(C("invertible", z), Same(Eq(C("cay", z), D(1)), Some(Vars(s), And(Ne(s, D(0)), Eq(z, s)))))), Not(And(Eq(D(2), D(0)), Eq(b, D(0)))))),
                    "The equation 2 = 0 speaks about the field, and s runs through its nonzero elements. If 2 = 0 and b = 0, every invertible element has the value one.",
                    "The clauses are Omega.QuadPoly.mem_ker_cayley_iff and cayley_ker_eq_scalars_iff."),
                Law("quadratic-cayley-range", "range_iff", "The range",
                    All(Vars(w), Same(Some(Vars(z), And(C("invertible", z), Eq(C("cay", z), w))), And(Eq(C("N", w), D(1)), Or(C("invertible", Plus(D(1), w)), And(Eq(w, Neg(D(1))), Or(Ne(Plus(Pow(b, D(2)), Times(D(4), c)), D(0)), Eq(D(2), D(0)))))))),
                    "For a nonzero discriminant the second condition follows from the first one.",
                    "This is Omega.QuadPoly.mem_range_cayley_iff."),
                Law("quadratic-cayley-surjective", "surjective_iff", "When every element of norm one is a value",
                    Same(All(Vars(w), If(Eq(C("N", w), D(1)), Some(Vars(z), And(C("invertible", z), Eq(C("cay", z), w))))), Or(Ne(Plus(Pow(b, D(2)), Times(D(4), c)), D(0)), And(Eq(D(2), D(0)), Not(Some(Vars(s), Eq(Pow(s, D(2)), c)))))),
                    "The element s runs through the field.",
                    "This is Omega.QuadPoly.cayley_surjective_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.Or, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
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
