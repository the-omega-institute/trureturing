using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalIntegral;

internal sealed class SquareRootsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalIntegral/SquareRoots";

    public DocumentDefinition Create()
    {
        Formula va = F.Id("a");
        Formula vb = F.Id("b");
        Formula vm = F.Id("m");
        Formula vn = F.Id("n");
        Formula vq = F.Id("q");
        Formula vr = F.Id("r");
        Formula vs = F.Id("s");
        Formula vsqrt = F.Id("sqrt");
        Formula vx = F.Id("x");
        Formula vy = F.Id("y");
        Formula vD = F.Id("D");
        Formula vG = F.Id("G");
        Formula vH = F.Id("H");
        Formula vI = F.Id("I");
        Formula vJ = F.Id("J");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The square root on an interval of nonnegative rational numbers as a sequence of interval maps: its characterization by the square and the sign, its integral, the rational numbers with a rational square root, and the intervals on which one map suffices.",
            H("Square roots as sequences of interval maps"),
            Blocks(
                Paragraph(Text("A stream extension F on a rational interval D is a sequence of monotone interval maps F(n), each with values inside those of the preceding one, and a computed rate at which the values become narrow for narrow intervals and large n. The value F(p) at a rational point p of D is the sequence of the intervals F(n)([p, p]). It may have no rational member. inside(I, J) says that the interval I lies in J, and mem(x, I) that the number x lies in I.")),
                Paragraph(Text("dyadic(x) says that the intervals x(k) are ordered, nested and at most 2^-k wide, overlap(x, y) that x(k) and y(k) meet at every level k, and within(x, D) that all intervals x(k) lie in D. Real numbers are compared by overlap. late(x) reads x one level later, so that a sum of two such sequences is again at most 2^-k wide.")),
                Paragraph(Text("enc(F, a, b) is the sequence of enclosures of the integral from a to b: level n cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F(n) there. integral(F, a, b) reads these enclosures at computed levels.")),
                Paragraph(Text("between(F, x, y) is the integral from x to y for two sequences of intervals, in whichever order the two numbers lie. An endpoint outside D is first moved to the nearest point of D. primitive(G, F, E) says that for rational x and y in E with x at most y the difference G(y) - G(x) overlaps (y - x) F([x, y]) at every level.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("square-root-iff", "square_root_iff", "The square root is determined by its square and its sign",
                    All(Vars(vx, vJ), If(And(Le(D(0), C("lower", vD)), C("convergent", vx),
                    C("within", vx, vD), C("convergent", vJ)), Same(C("overlap", vJ, C("along",
                    vsqrt, vx)), And(C("overlap", Times(vJ, vJ), vx), All(vn, Le(D(0), C("upper",
                    C("J", vn)))))))),
                    "along(sqrt, x) is the sequence of the values of order n at x(n). convergent says that the intervals are ordered and nested with widths that tend to zero.",
                    "This is Omega.SquareRoot.overlap_sqrt_iff."),
                Law("square-root-integral", "square_root_integral", "The integral of the square root",
                    If(Le(D(0), C("lower", vD)), And(C("primitive", vG, vsqrt, vD), All(Vars(va,
                    vb), If(And(Le(va, vb), C("inside", C("interval", va, vb), vD)), C("overlap",
                    C("integral", vsqrt, va, vb), Minus(C("G", vb), C("G", va))))), If(C("ordered",
                    vD), All(Vars(vx, vy), If(And(C("dyadic", vx), C("dyadic", vy)), C("overlap",
                    C("between", vsqrt, vx, vy), C("increment", vG, vx, vy))))))),
                    "G is the stream extension of (2/3) x sqrt(x) on D. increment(G, x, y) is the value of G at y minus the value at x, where an endpoint outside D is first moved to the nearest point of D.",
                    "These are Omega.SquareRoot.primitive_sqrt, integral_sqrt and integralBetween_sqrt."),
                Law("quotient-is-rational-square-iff", "quotient_is_rational_square_iff", "Which quotients have a rational square root",
                    All(Vars(vm, vn), If(Lt(D(0), vn), Same(Some(vs, Eq(Times(vs, vs), Frac(vm,
                    vn))), Some(vq, Eq(Times(vq, vq), Times(vm, vn)))))),
                    "m, n and q are natural numbers, and s is a rational number.",
                    "This is Omega.Arithmetic.natDiv_square_iff."),
                Law("exists-rational-without-square-root", "exists_rational_without_square_root", "Between two rational numbers one has no rational square root",
                    All(Vars(va, vb), If(Lt(va, vb), Some(vx, And(And(Lt(va, vx), Lt(vx, vb)),
                    All(vr, Not(Eq(Times(vr, vr), vx))), All(Vars(vI, vH), If(C("mem", vx, vI),
                    Not(C("meets", Times(C("H", vx), C("H", vx)), vx)))))))),
                    "x and r are rational numbers, H is an interval extension on the interval I of a function with rational values at rational points, and meets says that two intervals have a common point.",
                    "The number is that of Omega.Arithmetic.exists_not_rational_square, and the last part is the argument of Omega.Integral.exists_point_without_root for every interval that contains it."),
                Law("square-root-has-interval-extension-iff", "square_root_has_interval_extension_iff", "When one map of intervals gives the square root",
                    If(And(Le(D(0), C("lower", vD)), C("ordered", vD)), Same(Some(vH, All(vx,
                    If(C("mem", vx, vD), C("overlap", C("sqrt", vx), C("H", vx))))),
                    And(Eq(C("lower", vD), C("upper", vD)), Some(vr, Eq(Times(vr, vr), C("lower",
                    vD)))))),
                    "H runs through the interval extensions of functions with rational values at rational points. On an interval of positive length no such extension has the values of the square root.",
                    "This is Omega.SquareRoot.sqrt_extension_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula value) => new Formula.Not(value);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Frac(Formula top, Formula bottom) => new Formula.Fraction(top, bottom);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) =>
        Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
