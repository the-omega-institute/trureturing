using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class RationalVertexSpreadDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/RationalVertexSpread";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c");
        Formula lengths = And(Ne(C("dot", a, a), D(0)), Ne(C("dot", b, b), D(0)), Ne(C("dot", c, c), D(0)));
        Formula sides = And(Ne(C("s", a, b), D(0)), Ne(C("s", c, a), D(0)));
        Formula ab = C("s", a, b), ca = C("s", c, a), bc = C("s", b, c);
        Formula straight = Times(C("dot", a, a), C("dot", b, c)), product = Times(C("dot", a, b), C("dot", c, a));
        return DocumentDefinition.Create(ScribeNode.Create(
            "For rational vectors of any length the product of two side spreads exceeds the normalized Gram determinant by a square divided by a product of squared lengths, which bounds the vertex spread by one and gives the right-angle law for spreads.",
            H("Spreads of three rational vectors"),
            Blocks(
                Paragraph(Text("The vectors a, b and c have the same number n of rational coordinates, and n is any natural number. The number dot(a, b) is the sum of the products of their coordinates. Rational numbers are exact finite ratios compared by value.")),
                Paragraph(Text("The spread is s(a, b) = 1 − dot(a, b)² / (dot(a, a) dot(b, b)). The normalized Gram determinant G(a, b, c) is the determinant of the three by three matrix of pairings divided by dot(a, a) dot(b, b) dot(c, c). The vertex spread at a is S(a, b, c) = G(a, b, c) / (s(a, b) s(c, a)). For vectors on a sphere it is the square of the sine of the angle at a.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("spread-product-sub-gram", "spread_product_sub_gram", "The difference as a square over squared lengths",
                    All(Vars(a, b, c), If(lengths, Eq(Minus(Times(ab, ca), C("G", a, b, c)), Over(Sq(Paren(Minus(straight, product))), Times(Paren(Times(C("dot", a, a), C("dot", b, b))), Paren(Times(C("dot", c, c), C("dot", a, a)))))))),
                    "This is Omega.Geometry.BargmannGram.RankOne.spread_mul_sub_gram."),
                Law("vertex-spread-mem-unit", "vertex_spread_mem_unit", "The vertex spread lies between zero and one",
                    All(Vars(a, b, c), If(And(lengths, sides), And(Le(D(0), C("S", a, b, c)), Le(C("S", a, b, c), D(1))))),
                    "The hypotheses come from the applied theorem. If a length or a spread at a is zero, S is zero and the bounds still hold.",
                    "This is Omega.Geometry.BargmannGram.RankOne.vertexSpread_mem_unit."),
                Law("vertex-spread-eq-one-iff", "vertex_spread_eq_one_iff", "A vertex spread of one is a right angle",
                    All(Vars(a, b, c), If(And(lengths, sides), Same(Eq(C("S", a, b, c), D(1)), Eq(straight, product)))),
                    "The condition on the right says that the parts of b and c orthogonal to a are orthogonal to each other.",
                    "This is Omega.Geometry.BargmannGram.RankOne.vertexSpread_eq_one_iff."),
                Law("spread-right-angle-law-iff", "spread_right_angle_law_iff", "The right-angle law for spreads",
                    All(Vars(a, b, c), If(lengths, Same(Eq(bc, Minus(Plus(ab, ca), Times(ab, ca))), Or(Eq(straight, product), Eq(straight, Neg(Paren(product))))))),
                    "The first case on the right is the right angle at a. The second case occurs because spreads do not see the sign of a pairing. The sides may be degenerate. Only the hypothesis on a is needed. If b or c is zero, both sides hold.",
                    "This is Omega.Geometry.BargmannGram.RankOne.spread_pythagorean_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Over(Formula above, Formula below) => new Formula.Fraction(above, below);
    private static Formula Sq(Formula term) => new Formula.Power(term, D(2));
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
