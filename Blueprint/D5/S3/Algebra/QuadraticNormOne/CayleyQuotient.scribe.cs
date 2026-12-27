using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.QuadraticNormOne;

internal sealed class CayleyQuotientDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/QuadraticNormOne/CayleyQuotient";

    public DocumentDefinition Create()
    {
        Formula z = F.Id("z"), w = F.Id("w"), s = F.Id("s"), t = F.Id("t"), b = F.Id("b"), c = F.Id("c");
        return DocumentDefinition.Create(ScribeNode.Create(
            "In a quadratic algebra over a field with nonzero discriminant the quotient of an element by its conjugate identifies the invertible elements up to nonzero scalars with the elements of norm one, with an explicit inverse.",
            H("Invertible elements up to scalars are the elements of norm one"),
            Blocks(
                Paragraph(Text("The elements of the algebra are z = x + yt with t² = bt + c. The conjugate conj(z) is x + by − yt, the norm N(z) is x² + bxy − cy² and the discriminant is b² + 4c.")),
                Paragraph(Text("The coefficients lie in a field, which is given by its operations and a relation that plays the part of equality. Nothing is said about the inverse of zero.")),
                Paragraph(Text("The Cayley map sends z to cay(z) = z²/N(z), which is z/conj(z) for every invertible z.")),
                Paragraph(Text("The word decidable means that every element of the field is zero or not zero. For the rational numbers this is a theorem of OmegaMath.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("quadratic-units-norm-one", "units_and_norm_one", "Invertible elements and elements of norm one",
                    All(Vars(z), And(Same(C("invertible", z), Ne(C("N", z), D(0))), Same(Eq(C("N", z), D(1)), Eq(Times(z, C("conj", z)), D(1))))),
                    "The discriminant may be zero here.",
                    "The clauses are Omega.QuadPoly.isUnit_iff_norm_ne_zero and norm_eq_one_iff_mul_conj."),
                Law("quadratic-cayley-quotient", "cayley_quotient", "The Cayley map on classes of invertible elements",
                    If(Ne(Plus(Pow(b, D(2)), Times(D(4), c)), D(0)), And(All(Vars(z), If(C("invertible", z), And(Eq(C("N", C("cay", z)), D(1)), Eq(Times(C("cay", z), C("conj", z)), z)))), All(Vars(z, w), If(And(C("invertible", z), C("invertible", w)), And(Eq(C("cay", Times(z, w)), Times(C("cay", z), C("cay", w))), Same(Eq(C("cay", z), C("cay", w)), Some(Vars(s), And(Ne(s, D(0)), Eq(z, Times(s, w)))))))), If(F.Id("decidable"), All(Vars(w), If(Eq(C("N", w), D(1)), Some(Vars(z), And(C("invertible", z), Eq(C("cay", z), w)))))), All(Vars(w), If(And(Eq(C("N", w), D(1)), Ne(w, Neg(D(1)))), And(C("invertible", Plus(D(1), w)), Eq(C("cay", Plus(D(1), w)), w)))), C("invertible", Minus(Times(D(2), t), b)), Eq(C("cay", Minus(Times(D(2), t), b)), Neg(D(1))))),
                    "Together the clauses say that the map induces an isomorphism from the invertible elements up to nonzero scalars onto the elements of norm one, with explicit preimages. The scalar s lies in the field.",
                    "Only the clause that every element of norm one is a value assumes decidability.",
                    "This is Omega.QuadPoly.cayley_quotient_equiv."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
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
