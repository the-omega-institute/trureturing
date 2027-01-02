using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalIntegral;

internal sealed class StreamEndpointsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalIntegral/StreamEndpoints";

    public DocumentDefinition Create()
    {
        Formula va = F.Id("a");
        Formula vb = F.Id("b");
        Formula vc = F.Id("c");
        Formula ve = F.Id("e");
        Formula vn = F.Id("n");
        Formula vp = F.Id("p");
        Formula vq = F.Id("q");
        Formula vu = F.Id("u");
        Formula vw = F.Id("w");
        Formula vx = F.Id("x");
        Formula vy = F.Id("y");
        Formula vz = F.Id("z");
        Formula vD = F.Id("D");
        Formula vE = F.Id("E");
        Formula vF = F.Id("F");
        Formula vG = F.Id("G");
        Formula vH = F.Id("H");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The fundamental theorem for functions with irrational values, and integrals whose endpoints are sequences of rational intervals in any order: dependence on the numbers only, additivity and linearity.",
            H("Integrals between numbers given by intervals"),
            Blocks(
                Paragraph(Text("A stream extension F on a rational interval D is a sequence of monotone interval maps F(n), each with values inside those of the preceding one, and a computed rate at which the values become narrow for narrow intervals and large n. The value F(p) at a rational point p of D is the sequence of the intervals F(n)([p, p]). It may have no rational member. inside(I, J) says that the interval I lies in J, and mem(x, I) that the number x lies in I.")),
                Paragraph(Text("dyadic(x) says that the intervals x(k) are ordered, nested and at most 2^-k wide, overlap(x, y) that x(k) and y(k) meet at every level k, and within(x, D) that all intervals x(k) lie in D. Real numbers are compared by overlap. late(x) reads x one level later, so that a sum of two such sequences is again at most 2^-k wide.")),
                Paragraph(Text("enc(F, a, b) is the sequence of enclosures of the integral from a to b: level n cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F(n) there. integral(F, a, b) reads these enclosures at computed levels.")),
                Paragraph(Text("between(F, x, y) is the integral from x to y for two sequences of intervals, in whichever order the two numbers lie. An endpoint outside D is first moved to the nearest point of D. primitive(G, F, E) says that for rational x and y in E with x at most y the difference G(y) - G(x) overlaps (y - x) F([x, y]) at every level.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("primitive-iff-integral-differences", "primitive_iff_integral_differences", "The fundamental theorem for rational endpoints",
                    All(Vars(vF, vG, vE), If(And(C("inside", vE, vD), All(vx, If(C("mem", vx, vE),
                    C("convergent", C("G", vx))))), Same(C("primitive", vG, vF, vE), All(Vars(vx,
                    vy), If(And(Le(vx, vy), C("inside", C("interval", vx, vy), vE)), C("overlap",
                    C("enc", vF, vx, vy), Minus(C("G", vy), C("G", vx)))))))),
                    "G assigns a sequence of intervals to every rational number, and convergent says that the intervals are ordered and nested with widths that tend to zero.",
                    "This is Omega.Integral.StreamExtension.primitive_iff."),
                Law("primitives-differ-by-constant", "primitives_differ_by_constant", "Two primitives differ by a constant",
                    All(Vars(vF, vG, vH, vE, vp, vq), If(And(C("inside", vE, vD), All(vx,
                    If(C("mem", vx, vE), And(C("convergent", C("G", vx)), C("convergent", C("H",
                    vx))))), C("primitive", vG, vF, vE), C("primitive", vH, vF, vE), C("mem", vp,
                    vE), C("mem", vq, vE)), C("overlap", Minus(C("G", vq), C("H", vq)),
                    Minus(C("G", vp), C("H", vp))))),
                    "G and H assign sequences of intervals to the rational numbers. The two differences are convergent, so the overlap means that they are the same number. The case in which H is the indefinite integral determines every primitive up to a constant.",
                    "This combines Omega.Integral.StreamExtension.overlap_indefinite_primitive for G and for H."),
                Law("indefinite-integral", "indefinite_integral", "The indefinite integral and its derivative",
                    All(vF, And(All(vx, If(C("mem", vx, vD), C("overlap", C("enc", vF, C("lower",
                    vD), vx), C("indefinite", vF, vx)))), C("primitive", C("indefinite", vF), vF,
                    vD), All(Vars(ve, vx, vy, vn), If(And(Lt(D(0), ve), C("mem", vx, vD), C("mem",
                    vy, vD), Le(C("abs", Minus(vx, vy)), C("precision", vF, ve)), Le(C("stage", vF,
                    ve), vn)), And(Le(C("width", C("F", vn, C("hull", vx, vy))), ve), C("inside",
                    C("F", vx, vn), C("F", vn, C("hull", vx, vy))), C("inside", C("F", vy, vn),
                    C("F", vn, C("hull", vx, vy))), C("meets", Minus(C("indefinite", vF, vy, vn),
                    C("indefinite", vF, vx, vn)), Times(Minus(vy, vx), C("F", vn, C("hull", vx,
                    vy))))))))),
                    "hull(x, y) is the interval between x and y, and meets(I, J) says that two intervals have a common point. precision(F, e) and stage(F, e) are the two parts of the rate of F. The derivative of the indefinite integral is F with this rate.",
                    "These are Omega.Integral.StreamExtension.overlap_indefinite, primitive_indefinite and derivative_indefinite."),
                Law("integral-between-streams", "integral_between_streams", "The integral between two numbers given by intervals",
                    All(vF, If(C("ordered", vD), And(All(Vars(vx, vy), If(And(C("dyadic", vx),
                    C("dyadic", vy)), C("dyadic", C("between", vF, vx, vy)))), All(Vars(va, vb),
                    If(And(Le(va, vb), C("inside", C("interval", va, vb), vD)), C("overlap",
                    C("between", vF, C("const", va), C("const", vb)), C("integral", vF, va,
                    vb))))))),
                    "const(a) is the constant sequence of the intervals [a, a].",
                    "These are Omega.Integral.StreamExtension.isDyadic_integralBetween and overlap_integralBetween_const."),
                Law("between-streams-depends-on-numbers", "between_streams_depends_on_numbers", "The integral depends only on the numbers",
                    All(Vars(vF, vG, vx, vu, vy, vw), If(And(C("ordered", vD), All(vp, If(C("mem",
                    vp, vD), C("overlap", C("F", vp), C("G", vp)))), C("dyadic", vx), C("dyadic",
                    vu), C("dyadic", vy), C("dyadic", vw), C("overlap", vx, vu), C("overlap", vy,
                    vw)), C("overlap", C("between", vF, vx, vy), C("between", vG, vu, vw)))),
                    "This is Omega.Integral.StreamExtension.overlap_between."),
                Law("between-streams-additive", "between_streams_additive", "Additivity for endpoints in any order",
                    All(Vars(vF, vx, vy, vz), If(And(C("ordered", vD), C("dyadic", vx), C("dyadic",
                    vy), C("dyadic", vz)), And(C("dyadic", Plus(C("late", C("between", vF, vx,
                    vy)), C("late", C("between", vF, vy, vz)))), C("overlap", C("between", vF, vx,
                    vz), Plus(C("late", C("between", vF, vx, vy)), C("late", C("between", vF, vy,
                    vz)))), C("same", C("between", vF, vy, vx), Neg(C("between", vF, vx, vy)))))),
                    "same(x, y) says that the intervals of the two sequences have equal ends at every level.",
                    "These are Omega.Integral.StreamExtension.integralBetween_add and integralBetween_swap."),
                Law("between-streams-linear", "between_streams_linear", "Linearity for endpoints given by intervals",
                    All(Vars(vF, vG, vx, vy), If(And(C("ordered", vD), C("dyadic", vx), C("dyadic",
                    vy)), And(C("dyadic", Plus(C("late", C("between", vF, vx, vy)), C("late",
                    C("between", vG, vx, vy)))), C("overlap", C("between", Plus(vF, vG), vx, vy),
                    Plus(C("late", C("between", vF, vx, vy)), C("late", C("between", vG, vx,
                    vy)))), All(vc, C("overlap", C("between", Times(vc, vF), vx, vy), Times(vc,
                    C("between", vF, vx, vy))))))),
                    "The factor c is a rational number of either sign.",
                    "These are Omega.Integral.StreamExtension.integralBetween_sum and integralBetween_smul."),
                Law("between-streams-primitive", "between_streams_primitive", "The fundamental theorem for endpoints given by intervals",
                    All(Vars(vF, vG, vx, vy), If(And(C("ordered", vD), C("primitive", vG, vF, vD),
                    C("dyadic", vx), C("dyadic", vy)), And(C("dyadic", C("increment", vG, vx, vy)),
                    C("overlap", C("between", vF, vx, vy), C("increment", vG, vx, vy))))),
                    "increment(G, x, y) is the value of G at y minus the value at x, where an endpoint outside D is first moved to the nearest point of D.",
                    "This is Omega.Integral.StreamExtension.integralBetween_primitive."))));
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
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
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
