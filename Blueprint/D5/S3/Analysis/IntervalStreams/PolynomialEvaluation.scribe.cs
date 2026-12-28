using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class PolynomialEvaluationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/PolynomialEvaluation";

    public DocumentDefinition Create()
    {
        Formula vH = F.Id("H");
        Formula vI = F.Id("I");
        Formula vJ = F.Id("J");
        Formula vL = F.Id("L");
        Formula vh = F.Id("h");
        Formula vk = F.Id("k");
        Formula vn = F.Id("n");
        Formula vp = F.Id("p");
        Formula vx = F.Id("x");
        return DocumentDefinition.Create(ScribeNode.Create(
            "A rational polynomial and all its divided-power derivatives act on interval streams after a computed shift of levels, and the Taylor formula with its error term holds level by level for a point and a step given by streams.",
            H("Rational polynomials and their derivatives on interval streams"),
            Blocks(
                Paragraph(Text("A sequence I assigns to each level k an interval I(k) with rational endpoints. dyadic(I) says that the intervals are ordered, nested and at most 2^-k wide at level k, and overlap(I, J) that I(k) and J(k) overlap at every level. later(s, I) has level k + s of I as its level k.")),
                Paragraph(Text("eval(p, I) has the interval value of p on I(k) at level k. shift(p, I) is a number of levels computed from the coefficients of p and the first interval of I. coef(n, p) is the list of the coefficients of the divided-power derivative der(n, p, x) of order n, and quo(n, p, x, h) is the Taylor quotient. taylorOn(n, p, I, H) is the interval Taylor polynomial with the terms below degree n at the points of I and the steps in H, and horner(q, L) the interval value of q on L.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("polynomial-respects-overlap", "polynomial_respects_overlap", "Polynomials are functions on interval streams",
                    All(Vars(vp, vI, vJ), If(And(C("dyadic", vI), C("dyadic", vJ), C("overlap", vI,
                        vJ)), And(C("dyadic", C("later", C("shift", vp, vI), C("eval", vp, vI))),
                        C("dyadic", C("later", C("shift", vp, vJ), C("eval", vp, vJ))), C("overlap",
                        C("later", C("shift", vp, vI), C("eval", vp, vI)), C("later", C("shift", vp,
                        vJ), C("eval", vp, vJ)))))),
                    "The number of extra levels depends on the stream, so the two sides may be read from different levels.",
                    "This is Omega.RatioPolynomial.evaluate_respects_overlap."),
                Law("derivative-streams", "derivative_streams", "Derivatives of every order along a stream",
                    All(Vars(vn, vp, vI), If(C("dyadic", vI), And(C("dyadic", C("eval", C("coef",
                        vn, vp), C("later", C("shift", C("coef", vn, vp), vI), vI))), All(Vars(vk, vx),
                        If(C("mem", vx, C("later", C("shift", C("coef", vn, vp), vI), vI, vk)),
                        And(C("mem", C("der", vn, vp, vx), C("eval", C("coef", vn, vp), C("later",
                        C("shift", C("coef", vn, vp), vI), vI), vk)), All(vh, If(C("mem", Plus(vx, vh),
                        C("later", C("shift", C("coef", vn, vp), vI), vI, vk)), C("mem", C("quo", vn,
                        vp, vx, vh), C("eval", C("coef", vn, vp), C("later", C("shift", C("coef", vn,
                        vp), vI), vI), vk)))))))))),
                    "Here later(s, I, k) is level k of later(s, I). The Taylor quotient of order one is the difference quotient.",
                    "These are Omega.RatioPolynomial.isDyadic_derivativeAt and quotient_mem_derivativeAt_values."),
                Law("difference-quotient-in-derivative-stream", "difference_quotient_in_derivative_stream", "Difference quotients lie in the derivative stream",
                    All(Vars(vp, vI, vk, vx, vh), If(And(C("mem", vx, C("later", C("shift",
                        C("coef", D(1), vp), vI), vI, vk)), C("mem", Plus(vx, vh), C("later",
                        C("shift", C("coef", D(1), vp), vI), vI, vk)), Ne(vh, D(0))), C("mem",
                        Frac(Minus(C("val", vp, Plus(vx, vh)), C("val", vp, vx)), vh), C("eval",
                        C("coef", D(1), vp), C("later", C("shift", C("coef", D(1), vp), vI), vI), vk)))),
                    "Here later(s, I, k) is level k of later(s, I). The quotient is taken at rational points with a step other than zero.",
                    "These are Omega.RatioPolynomial.quotient_one_eq, quotient_mem_derivativeAt_values and Omega.RatioInterval.mem_congr."),
                Law("taylor-formula-along-streams", "taylor_formula_along_streams", "The Taylor formula for points and steps known by intervals",
                    All(Vars(vn, vp), And(All(Vars(vI, vH, vL, vx, vh), If(And(C("mem", vx, vI),
                        C("mem", vh, vH), C("mem", vx, vL), C("mem", Plus(vx, vh), vL)), C("mem",
                        C("val", vp, Plus(vx, vh)), Plus(C("taylorOn", vn, vp, vI, vH), Times(Pow(vH,
                        vn), C("horner", C("coef", vn, vp), vL)))))), All(Vars(vI, vH, vL),
                        If(And(C("ordered", vI), C("ordered", vH), C("inside", vI, vL), C("inside",
                        Plus(vI, vH), vL)), C("overlap", C("eval", vp, Plus(vI, vH)),
                        Plus(C("taylorOn", vn, vp, vI, vH), Times(Pow(vH, vn), C("horner", C("coef",
                        vn, vp), vL)))))))),
                    "In the second clause I, H and L are sequences, and inside(I, L) and inside(I + H, L) hold at every level. coef(n, p) belongs to the divided-power derivative of order n. The points and steps may be known through intervals only.",
                    "These are Omega.RatioPolynomial.value_mem_intervalTaylor and overlap_evaluate_add."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Frac(Formula top, Formula bottom) => new Formula.Fraction(top, bottom);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
