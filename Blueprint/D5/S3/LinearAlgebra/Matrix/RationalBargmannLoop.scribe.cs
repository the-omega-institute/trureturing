using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class RationalBargmannLoopDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), k = F.Id("k"), l = F.Id("l"), m = F.Id("m"), p = F.Id("p"), q = F.Id("q"), s = F.Id("s"), x = F.Id("x"), y = F.Id("y"), z = F.Id("z");
        Formula scaled = And(Ne(k, D(0)), Ne(l, D(0)), Ne(m, D(0)));
        Formula lengths = And(Ne(C("dot", a, a), D(0)), Ne(C("dot", b, b), D(0)), Ne(C("dot", c, c), D(0)));
        Formula loop = C("B", a, b, c);
        return DocumentDefinition.Create(ScribeNode.Create(
            "The cyclic product of overlaps of three rational vectors of any length is a trace of projections, squares to the product of the squared overlaps and gives the normalized Gram determinant.",
            H("The cyclic invariant of three rational vectors"),
            Blocks(
                Paragraph(Text("The vectors a, b and c have the same number n of rational coordinates, and n is any natural number. The number dot(a, b) is the sum of the products of their coordinates. Rational numbers are exact finite ratios compared by value.")),
                Paragraph(Text("The squared overlap is K(a, b) = dot(a, b)² / (dot(a, a) dot(b, b)). The cyclic invariant is B(a, b, c) = dot(a, b) dot(b, c) dot(c, a) / (dot(a, a) dot(b, b) dot(c, c)). The normalized Gram determinant G(a, b, c) is the determinant of the three by three matrix of pairings divided by the same denominator. The inverse of zero is zero, so the values are defined for all vectors.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("loop-scale", "loop_scale", "Rescaling does not change the cyclic invariant",
                    All(Vars(a, b, c, k, l, m), If(scaled, Eq(C("B", Times(k, a), Times(l, b), Times(m, c)), loop))),
                    "The factors are rational numbers other than zero, of either sign. The invariant therefore depends only on the three lines.",
                    "This is Omega.Geometry.BargmannGram.RankOne.loop_scale."),
                Law("gram-scale", "gram_scale", "Rescaling does not change the normalized Gram determinant",
                    All(Vars(a, b, c, k, l, m), If(scaled, Eq(C("G", Times(k, a), Times(l, b), Times(m, c)), C("G", a, b, c)))),
                    "This is Omega.Geometry.BargmannGram.RankOne.gram_scale."),
                Law("loop-square", "loop_square", "The square of the cyclic invariant",
                    All(Vars(a, b, c), Eq(Sq(loop), Times(Times(C("K", a, b), C("K", b, c)), C("K", c, a)))),
                    "The overlaps determine the invariant up to its sign.",
                    "This is Omega.Geometry.BargmannGram.RankOne.loop_sq."),
                Law("projection-loop-trace", "projection_loop_trace", "The cyclic invariant as a trace",
                    All(Vars(a, b, c), Eq(C("trace", C("product", C("P", a), C("P", b), C("P", c))), loop)),
                    "P(v) is the n by n matrix with entries v(i) v(j) / dot(v, v), the projection onto the line of v.",
                    "This is Omega.Geometry.BargmannGram.RankOne.trace_projection_triple."),
                Law("symmetric-determinant", "symmetric_determinant", "The determinant of a symmetric three by three matrix",
                    All(Vars(x, y, z, p, q, s), Eq(C("det", C("row", x, p, s), C("row", p, y, q), C("row", s, q, z)), Minus(Plus(Times(Times(x, y), z), Times(D(2), Times(Times(p, q), s))), Paren(Plus(Plus(Times(Sq(p), z), Times(Sq(q), x)), Times(Sq(s), y)))))),
                    "The entries lie in any commutative ring: a type with operations and a congruence relation up to which the ring laws hold. With the pairings of a, b and c as entries, the right side is the numerator of the normalized Gram determinant.",
                    "This is Omega.GramDeterminant.det3_symmetric."),
                Law("gram-closed-form", "gram_closed_form", "The normalized Gram determinant from the cyclic invariant",
                    All(Vars(a, b, c), If(lengths, Eq(C("G", a, b, c), Minus(Plus(D(1), Times(D(2), loop)), Paren(Plus(Plus(C("K", a, b), C("K", b, c)), C("K", c, a))))))),
                    "The three vectors must be nonzero. For a zero vector the left side is zero and the right side need not be.",
                    "This is Omega.Geometry.BargmannGram.RankOne.gram_closed."),
                Law("gram-nonnegative", "gram_nonnegative", "The normalized Gram determinant is nonnegative",
                    All(Vars(a, b, c), If(Ne(C("dot", a, a), D(0)), Le(D(0), C("G", a, b, c)))),
                    "The hypothesis on a comes from the applied theorem. For a = 0 the value is zero, so the bound holds there too.",
                    "This is Omega.Geometry.BargmannGram.RankOne.gram_nonneg."))));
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
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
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
