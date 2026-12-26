using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class BargmannGramDeterminantDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/BargmannGramDeterminant";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula c = F.Id("c");
        Formula k = F.Id("k");
        Formula l = F.Id("l");
        Formula m = F.Id("m");
        Formula ka = Times(k, a);
        Formula lb = Times(l, b);
        Formula mc = Times(m, c);
        Formula nonzero = And(Ne(k, D(0)), Ne(l, D(0)), Ne(m, D(0)));
        Formula qa = C("q", a);
        Formula qb = C("q", b);
        Formula qc = C("q", c);
        Formula ab = C("dot", a, b);
        Formula bc = C("dot", b, c);
        Formula ca = C("dot", c, a);
        Formula zero = F.Id("zero");
        Formula lengths = Times(Times(qa, qb), qc);
        Formula cross = Plus(Plus(Times(Sq(ab), qc), Times(Sq(bc), qa)), Times(Sq(ca), qb));
        Formula numerator = Minus(Plus(lengths, Times(D(2), Times(Times(ab, bc), ca))), Paren(cross));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Scalings of the normalised triple product and Gram value of three quadruples, and the Gram value over a common denominator.",
            H("The normalised Gram value of three integer quadruples"),
            Blocks(
                Paragraph(Text("The arguments a, b and c are quadruples of integers, with dot product dot(a, b) and squared length q(a) = dot(a, a). The squared normalised dot product is kappa(a, b) = dot(a, b)² / (q(a) q(b)). The normalised triple product is B(a, b, c) = dot(a, b) dot(b, c) dot(c, a) / (q(a) q(b) q(c)). The normalised Gram value is defined by the formula G(a, b, c) = 1 + 2B(a, b, c) − (kappa(a, b) + kappa(b, c) + kappa(c, a)).")),
                Paragraph(Text("Values are signed ratios of integers. A quotient with denominator zero is the undefined value, which is equal only to itself, so the two scaling laws also hold when a quadruple is zero.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("bargmann-triple-scale", "bargmann_triple_scale", "The triple product",
                    All(Vars(a, b, c, k, l, m), If(nonzero, Eq(C("B", ka, lb, mc), C("B", a, b, c)))),
                    "The factors k, l and m are integers of either sign, one for each quadruple.",
                    "This is Omega.Geometry.BargmannGram.bargmann3_scale."),
                Law("gram-triple-scale", "gram_triple_scale", "The normalised Gram value",
                    All(Vars(a, b, c, k, l, m), If(nonzero, Eq(C("G", ka, lb, mc), C("G", a, b, c)))),
                    "The value G is given by its formula. The factors enter it only through squares.",
                    "This is Omega.Geometry.BargmannGram.detGram3_scale."),
                Law("gram-triple-value", "gram_triple_value", "The value over a common denominator",
                    All(Vars(a, b, c), If(And(Ne(a, zero), Ne(b, zero), Ne(c, zero)),
                        Eq(C("G", a, b, c), new Formula.Fraction(numerator, lengths)))),
                    "Here zero is the quadruple (0, 0, 0, 0). The numerator is the expansion of the determinant of the three by three matrix of dot products of a, b and c.",
                    "The three hypotheses are those of the library theorem. The identity does not need them, because both sides are the undefined value when a quadruple is zero, but the library does not state it without them.",
                    "This is Omega.Geometry.BargmannGram.detGram3_value."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Sq(Formula term) => new Formula.Power(term, D(2));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
