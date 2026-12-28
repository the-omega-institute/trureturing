using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class PolynomialTaylorIncrementDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/PolynomialTaylorIncrement";

    public DocumentDefinition Create()
    {
        Formula vI = F.Id("I");
        Formula vJ = F.Id("J");
        Formula vX = F.Id("X");
        Formula vc = F.Id("c");
        Formula vh = F.Id("h");
        Formula vn = F.Id("n");
        Formula vp = F.Id("p");
        Formula vx = F.Id("x");
        Formula vy = F.Id("y");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The error of a Taylor polynomial of a rational polynomial at a finite step is the power of the step times an explicit quotient, and on an interval with different ends a rational interval J satisfies the error bound h^n J for all nonzero steps exactly when it contains the divided-power derivative of order n at every rational point.",
            H("Finite increments of rational polynomials with an exact error"),
            Blocks(
                Paragraph(Text("A polynomial p is a finite list of rational coefficients. val(p, x) is its value at the rational number x, and der(n, p, x) is its divided-power derivative of order n at x, the ordinary derivative of order n divided by n!. The Taylor quotient quo(n, p, x, h) is a polynomial expression in x and h that is also defined for h = 0.")),
                Paragraph(Text("mem(z, J) says that z lies between the two endpoints of the interval J, in whichever order these are given, and interval(x, y) has the endpoints x and y. The list coef(n, p) has the coefficients of the divided-power derivative of order n. horner(q, I) and powerSum(q, I) are the interval values of q on I in nested form and as a sum of powers. The list absolute(p) has the absolute values of the coefficients of p.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("jet-prediction-error", "jet_prediction_error", "The exact error of a second-order jet",
                    All(Vars(vp, vx, vh), And(Eq(C("jet", vp, vx), C("triple", C("val", vp, vx),
                        C("der", D(1), vp, vx), C("der", D(2), vp, vx))), Eq(Minus(C("val", vp,
                        Plus(vx, vh)), C("predict", C("jet", vp, vx), vh)), Times(Pow(vh, D(3)),
                        C("quo", D(3), vp, vx, vh))))),
                    "triple(u, v, w) is the jet with these three coefficients, and predict evaluates a jet at the step h. For the step zero both sides of the last equation are zero.",
                    "These are Omega.RatioPolynomial.jet_equivalent and value_sub_predict_jet."),
                Law("jet-prediction-enclosure", "jet_prediction_enclosure", "An interval for the error of a second-order jet",
                    All(Vars(vp, vx, vh), And(All(vJ, If(All(vy, If(C("mem", vy, C("interval", vx,
                        Plus(vx, vh))), C("mem", C("der", D(3), vp, vy), vJ))), C("mem", Minus(C("val",
                        vp, Plus(vx, vh)), C("predict", C("jet", vp, vx), vh)), Times(Pow(vh, D(3)),
                        vJ)))), All(vI, If(And(C("mem", vx, vI), C("mem", Plus(vx, vh), vI)), C("mem",
                        Minus(C("val", vp, Plus(vx, vh)), C("predict", C("jet", vp, vx), vh)),
                        Times(Pow(vh, D(3)), C("horner", C("coef", D(3), vp), vI))))))),
                    "horner(coef(3, p), I) is the interval value in nested form of the third divided-power derivative on I. The condition in the first clause runs over the rational points between x and x + h only. h may be negative.",
                    "These are Omega.RatioPolynomial.value_sub_predict_jet_mem and value_sub_predict_jet_mem_horner."),
                Law("taylor-error-enclosure", "taylor_error_enclosure", "The Taylor formula of every order with its error",
                    All(Vars(vn, vp, vx, vh), And(Eq(C("val", vp, Plus(vx, vh)), Plus(C("taylor",
                        vn, vp, vx, vh), Times(Pow(vh, vn), C("quo", vn, vp, vx, vh)))), All(vJ,
                        If(All(vy, If(C("mem", vy, C("interval", vx, Plus(vx, vh))), C("mem", C("der",
                        vn, vp, vy), vJ))), C("mem", C("err", vn, vp, vx, vh), Times(Pow(vh, vn),
                        vJ)))), All(vI, If(And(C("mem", vx, vI), C("mem", Plus(vx, vh), vI)),
                        And(C("mem", C("err", vn, vp, vx, vh), Times(Pow(vh, vn), C("horner", C("coef",
                        vn, vp), vI))), C("mem", C("err", vn, vp, vx, vh), Times(Pow(vh, vn),
                        C("powerSum", C("coef", vn, vp), vI)))))))),
                    "taylor(n, p, x, h) is the sum of the terms der(i, p, x) h^i with i < n, and err(n, p, x, h) is p(x + h) minus this sum.",
                    "These are Omega.RatioPolynomial.value_add_eq, error_mem, error_mem_horner and error_mem_powerSum."),
                Law("taylor-error-enclosure-iff", "taylor_error_enclosure_iff", "The condition on the derivative is necessary",
                    All(Vars(vn, vp, vI, vJ), If(Ne(C("lower", vI), C("upper", vI)),
                        Same(All(Vars(vx, vh), If(And(C("mem", vx, vI), C("mem", Plus(vx, vh), vI),
                        Ne(vh, D(0))), C("mem", C("err", vn, vp, vx, vh), Times(Pow(vh, vn), vJ)))),
                        All(vy, If(C("mem", vy, vI), C("mem", C("der", vn, vp, vy), vJ)))))),
                    "err(n, p, x, h) is the Taylor error of order n. If the two ends of I agree, no step other than zero is available and the condition on the left holds for every J.",
                    "This is Omega.RatioPolynomial.error_mem_iff."),
                Law("taylor-error-bound", "taylor_error_bound", "A bound computed from the coefficients",
                    All(vn, And(All(Vars(vp, vx, vh, vX), If(And(Le(Abs(vx), vX), Le(Abs(Plus(vx,
                        vh)), vX)), Le(Abs(C("err", vn, vp, vx, vh)), Times(Abs(Pow(vh, vn)), C("der",
                        vn, C("absolute", vp), vX))))), All(Vars(vc, vx, vh), Eq(C("err", vn,
                        C("monomial", vn, vc), vx, vh), Times(Pow(vh, vn), vc))))),
                    "err(n, p, x, h) is the Taylor error of order n, and monomial(n, c) the polynomial c X^n.",
                    "These are Omega.RatioPolynomial.abs_error_le and error_monomial."),
                Law("second-difference-error", "second_difference_error", "The error of the centred second difference",
                    All(Vars(vx, vh), If(Ne(vh, D(0)), And(All(Vars(vp, vJ), If(All(vy, If(C("mem",
                        vy, C("interval", Minus(vx, vh), Plus(vx, vh))), C("mem", C("der", D(4), vp,
                        vy), vJ))), C("mem", Minus(Frac(C("second", vp, vx, vh), Pow(vh, D(2))),
                        Times(D(2), C("der", D(2), vp, vx))), Times(Pow(vh, D(2)), Plus(vJ, vJ))))),
                        All(Vars(vp, vX), If(Le(Plus(Abs(vx), Abs(vh)), vX),
                        Le(Abs(Minus(Frac(C("second", vp, vx, vh), Pow(vh, D(2))), Times(D(2), C("der",
                        D(2), vp, vx)))), Times(Times(D(2), C("der", D(4), C("absolute", vp), vX)),
                        Pow(vh, D(2)))))), All(vc, Eq(Minus(Frac(C("second", C("monomial", D(4), vc),
                        vx, vh), Pow(vh, D(2))), Times(D(2), C("der", D(2), C("monomial", D(4), vc),
                        vx))), Times(Times(D(2), vc), Pow(vh, D(2)))))))),
                    "second(p, x, h) = p(x + h) - 2 p(x) + p(x - h), and 2 der(2, p, x) is the ordinary second derivative. The last clause shows that the factor h^2 cannot be improved.",
                    "These are Omega.RatioPolynomial.secondDifference_div_sub_mem, abs_secondDifference_div_sub_le_explicit and secondDifference_div_sub_monomial."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Abs(Formula body) => new Formula.Absolute(body);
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
