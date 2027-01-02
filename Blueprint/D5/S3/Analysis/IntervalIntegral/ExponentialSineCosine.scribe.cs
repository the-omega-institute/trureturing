using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalIntegral;

internal sealed class ExponentialSineCosineDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine";

    public DocumentDefinition Create()
    {
        Formula va = F.Id("a");
        Formula vb = F.Id("b");
        Formula vcos = F.Id("cos");
        Formula vexp = F.Id("exp");
        Formula vk = F.Id("k");
        Formula vm = F.Id("m");
        Formula vn = F.Id("n");
        Formula vs = F.Id("s");
        Formula vsin = F.Id("sin");
        Formula vx = F.Id("x");
        Formula vy = F.Id("y");
        Formula vB = F.Id("B");
        Formula vD = F.Id("D");
        Formula vE = F.Id("E");
        Formula vI = F.Id("I");
        Formula vJ = F.Id("J");
        Formula vK = F.Id("K");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The exponential function, the sine and the cosine as sequences of interval maps given by their power series: addition formulas, positivity and integrals, also between numbers given by intervals.",
            H("The exponential function, the sine and the cosine"),
            Blocks(
                Paragraph(Text("A stream extension F on a rational interval D is a sequence of monotone interval maps F(n), each with values inside those of the preceding one, and a computed rate at which the values become narrow for narrow intervals and large n. The value F(p) at a rational point p of D is the sequence of the intervals F(n)([p, p]). It may have no rational member. inside(I, J) says that the interval I lies in J, and mem(x, I) that the number x lies in I.")),
                Paragraph(Text("dyadic(x) says that the intervals x(k) are ordered, nested and at most 2^-k wide, overlap(x, y) that x(k) and y(k) meet at every level k, and within(x, D) that all intervals x(k) lie in D. Real numbers are compared by overlap. late(x) reads x one level later, so that a sum of two such sequences is again at most 2^-k wide.")),
                Paragraph(Text("enc(F, a, b) is the sequence of enclosures of the integral from a to b: level n cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F(n) there. integral(F, a, b) reads these enclosures at computed levels.")),
                Paragraph(Text("between(F, x, y) is the integral from x to y for two sequences of intervals, in whichever order the two numbers lie. An endpoint outside D is first moved to the nearest point of D. primitive(G, F, E) says that for rational x and y in E with x at most y the difference G(y) - G(x) overlaps (y - x) F([x, y]) at every level.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("partial-sums-in-values", "partial_sums_in_values", "The interval values belong to the power series",
                    All(Vars(vs, vD, vI, vx, vn, vm), If(And(All(vk, Le(C("abs", C("s", vk)),
                    D(1))), C("ordered", vI), C("inside", vI, vD), C("mem", vx, vI), Le(vn, vm)),
                    C("mem", C("partialSum", vs, vm, vx), C("series", vs, vD, vn, vI)))),
                    "partialSum(s, m, x) is the sum of s(k) x^k / k! for k up to m, and series(s, D, n, I) the value of order n at I of the stream extension with this power series.",
                    "This is Omega.PowerSeries.partialSum_mem_dividedExtension."),
                Law("exponential-addition", "exponential_addition", "The exponential function of a sum",
                    And(All(Vars(vI, vJ, vK, vn), If(And(C("ordered", vI), C("ordered", vJ),
                    C("ordered", vK), C("inside", vI, vD), C("inside", vJ, vE), C("inside", vK,
                    vB), C("meets", vK, Plus(vI, vJ))), C("meets", C("exp", vn, vK), Times(C("exp",
                    vn, vI), C("exp", vn, vJ))))), All(Vars(vx, vy), If(And(C("mem", vx, vD),
                    C("mem", vy, vE)), C("convergent", Times(C("exp", vx), C("exp", vy)))))),
                    "The three values are those of the exponential function on B, D and E, and meets(I, J) says that two intervals have a common point. The product at rational points is a convergent sequence of intervals, so the first part determines exp(x + y).",
                    "These are Omega.PowerSeries.exp_add_of_overlap and convergent_exp_mul."),
                Law("trigonometric-identities", "trigonometric_identities", "The addition formulas and the sum of the squares",
                    And(All(Vars(vI, vJ, vn), If(And(C("ordered", vI), C("ordered", vJ),
                    C("inside", vI, vD), C("inside", vJ, vE)), And(All(vK, If(And(C("ordered", vK),
                    C("inside", vK, vB), C("meets", vK, Plus(vI, vJ))), And(C("meets", C("cos", vn,
                    vK), Minus(Times(C("cos", vn, vI), C("cos", vn, vJ)), Times(C("sin", vn, vI),
                    C("sin", vn, vJ)))), C("meets", C("sin", vn, vK), Plus(Times(C("sin", vn, vI),
                    C("cos", vn, vJ)), Times(C("cos", vn, vI), C("sin", vn, vJ))))))),
                    If(C("meets", vI, vJ), C("mem", D(1), Plus(Times(C("cos", vn, vI), C("cos", vn,
                    vI)), Times(C("sin", vn, vJ), C("sin", vn, vJ)))))))), All(Vars(vx, vy),
                    If(And(C("mem", vx, vD), C("mem", vy, vE)), And(C("convergent",
                    Minus(Times(C("cos", vx), C("cos", vy)), Times(C("sin", vx), C("sin", vy)))),
                    C("convergent", Plus(Times(C("sin", vx), C("cos", vy)), Times(C("cos", vx),
                    C("sin", vy))))))), All(vx, If(And(C("mem", vx, vD), C("mem", vx, vE)),
                    C("convergent", Plus(Times(C("cos", vx), C("cos", vx)), Times(C("sin", vx),
                    C("sin", vx))))))),
                    "Each value is taken on the domain that contains its argument, as in the preceding law. The right sides at rational points are convergent sequences of intervals, so these are equalities of numbers.",
                    "These are Omega.PowerSeries.cos_add_of_overlap, sin_add_of_overlap, cos_sin_square_of_overlap, convergent_cos_formula, convergent_sin_formula and convergent_cos_sin_square."),
                Law("exponential-positive", "exponential_positive", "The exponential function is positive",
                    All(vx, If(C("mem", vx, vD), And(Lt(D(0), C("floor", vx)), All(vn,
                    If(Le(C("level", vD, vx), vn), Le(C("floor", vx), C("lower", C("exp", vx,
                    vn)))))))),
                    "floor(x) is a computed rational number and level(D, x) a computed natural number.",
                    "This is Omega.PowerSeries.exp_pos."),
                Law("exponential-integral", "exponential_integral", "The integral of the exponential function",
                    And(C("primitive", vexp, vexp, vD), All(Vars(va, vb), If(And(Le(va, vb),
                    C("inside", C("interval", va, vb), vD)), C("overlap", C("integral", vexp, va,
                    vb), Minus(C("exp", vb), C("exp", va))))), If(C("ordered", vD), All(Vars(vx,
                    vy), If(And(C("dyadic", vx), C("dyadic", vy)), C("overlap", C("between", vexp,
                    vx, vy), C("increment", vexp, vx, vy)))))),
                    "increment(G, x, y) is the value of G at y minus the value at x, where an endpoint outside D is first moved to the nearest point of D.",
                    "These are Omega.PowerSeries.primitive_exp, integral_exp and integralBetween_exp."),
                Law("sine-cosine-integrals", "sine_cosine_integrals", "The integrals of the sine and the cosine",
                    And(C("primitive", vsin, vcos, vD), C("primitive", Neg(vcos), vsin, vD),
                    All(Vars(va, vb), If(And(Le(va, vb), C("inside", C("interval", va, vb), vD)),
                    And(C("overlap", C("integral", vcos, va, vb), Minus(C("sin", vb), C("sin",
                    va))), C("overlap", C("integral", vsin, va, vb), Minus(C("cos", va), C("cos",
                    vb)))))), If(C("ordered", vD), All(Vars(vx, vy), If(And(C("dyadic", vx),
                    C("dyadic", vy)), And(C("overlap", C("between", vcos, vx, vy), C("increment",
                    vsin, vx, vy)), C("overlap", C("between", vsin, vx, vy), C("increment", vcos,
                    vy, vx))))))),
                    "The second integral is the value of the cosine at the lower endpoint minus the value at the upper one.",
                    "These are Omega.PowerSeries.primitive_sin, primitive_neg_cos, integral_cos, integral_sin, integralBetween_cos and integralBetween_sin."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Neg(Formula value) => new Formula.Negate(value);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
