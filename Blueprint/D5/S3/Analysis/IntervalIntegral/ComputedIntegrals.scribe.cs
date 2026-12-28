using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalIntegral;

internal sealed class ComputedIntegralsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalIntegral/ComputedIntegrals";

    public DocumentDefinition Create()
    {
        Formula vD = F.Id("D");
        Formula vF = F.Id("F");
        Formula vI = F.Id("I");
        Formula vL = F.Id("L");
        Formula vM = F.Id("M");
        Formula va = F.Id("a");
        Formula vb = F.Id("b");
        Formula vf = F.Id("f");
        Formula vinverse = F.Id("inverse");
        Formula vk = F.Id("k");
        Formula vn = F.Id("n");
        Formula vp = F.Id("p");
        Formula vx = F.Id("x");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Integrals of rational polynomials, of Lipschitz functions and of the reciprocal are computed streams of rational intervals of stated width.",
            H("Integrals of polynomials, Lipschitz functions and the reciprocal"),
            Blocks(
                Paragraph(Text("A polynomial p is a finite list of rational coefficients with the value val(p, x) at x, the interval value horner(p, I) on I and the antiderivative anti(p) taken term by term, with constant term zero. slope(p, a, b) is a bound of the slopes of p on [a, b] computed from the coefficients.")),
                Paragraph(Text("enc(F, a, b, n) cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F there. integral(F, a, b) reads these enclosures at computed levels. dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide, and mem(x, J) that x lies in J.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("polynomial-enclosures", "polynomial_enclosures", "The enclosures of the integral of a polynomial",
                    All(Vars(vp, va, vb), If(Le(va, vb), And(C("nested", C("enc", vp, va, vb)),
                        All(vn, And(Le(C("width", C("enc", vp, va, vb, vn)), Frac(Times(C("slope", vp,
                        va, vb), Pow(Minus(vb, va), D(2))), Pow(D(2), vn))), C("mem", Minus(C("val",
                        C("anti", vp), vb), C("val", C("anti", vp), va)), C("enc", vp, va, vb, vn))))))),
                    "enc(p, a, b, n) uses the nested form of p as the interval extension.",
                    "These are Omega.Integral.nested_enclosure_horner, abs_width_enclosure_horner_le and antiderivative_mem_enclosure_horner."),
                Law("polynomial-integral", "polynomial_integral", "The integral of a polynomial is the increment of the antiderivative",
                    All(Vars(vp, va, vb), If(Le(va, vb), And(C("dyadic", C("integral", vp, va,
                        vb)), All(vx, Same(All(vk, C("mem", vx, C("integral", vp, va, vb, vk))), Eq(vx,
                        Minus(C("val", C("anti", vp), vb), C("val", C("anti", vp), va))))), All(vx,
                        Eq(C("der", D(1), C("anti", vp), vx), C("val", vp, vx)))))),
                    "The only rational number in all intervals is the increment of the antiderivative. der(1, q, x) is the first derivative.",
                    "These are Omega.Integral.isDyadic_polynomialIntegral, mem_polynomialIntegral_iff and Omega.RatioPolynomial.derivativeAt_antiderivative."),
                Law("extension-of-polynomial-integral", "extension_of_polynomial_integral", "Every extension of a polynomial has the same integral",
                    All(Vars(vp, vF, va, vb), If(And(Le(va, vb), C("inside", C("interval", va, vb),
                        vD), C("extends", vF, vp, va, vb)), All(vx, Same(All(vk, C("mem", vx,
                        C("integral", vF, va, vb, vk))), Eq(vx, Minus(C("val", C("anti", vp), vb),
                        C("val", C("anti", vp), va))))))),
                    "extends(F, p, a, b) says that F contains p(x) at every rational x between a and b.",
                    "This is Omega.Integral.mem_integral_iff."),
                Law("lipschitz-function-integral", "lipschitz_function_integral", "The integral of a function with a Lipschitz constant",
                    All(Vars(vf, va, vb, vL), If(And(Le(va, vb), Le(D(0), vL), C("lipschitz", vf,
                        vL, va, vb)), And(All(vI, If(C("inside", vI, C("interval", va, vb)), All(vx,
                        If(C("inside", C("interval", vx, vx), vI), C("mem", C("f", vx), C("hull", vf,
                        vL, vI)))))), C("dyadic", C("integral", C("hull", vf, vL), va, vb)), All(vn,
                        Eq(C("width", C("enc", C("hull", vf, vL), va, vb, vn)), Frac(Times(vL,
                        Pow(Minus(vb, va), D(2))), Pow(D(2), vn))))))),
                    "lipschitz(f, L, a, b) says that the absolute value of f(x) - f(y) is at most L times that of x - y for rational x and y between a and b. For I = [u, v] the interval hull(f, L, I) has the centre (f(u) + f(v))/2 and the width L(v - u).",
                    "These are Omega.Integral.mem_lipschitzValue and lipschitz_integral."),
                Law("lipschitz-condition-of-linear-width", "lipschitz_condition_of_linear_width", "The Lipschitz condition is necessary",
                    All(Vars(vF, vM), If(C("linearWidth", vF, vM), C("lipschitz", C("pointValue",
                        vF), vM, vD))),
                    "pointValue(F) sends x to the value of F at the interval [x, x].",
                    "This is Omega.Integral.lipschitz_of_factor."),
                Law("reciprocal-integral", "reciprocal_integral", "The integral of the reciprocal",
                    All(Vars(va, vb), If(And(Lt(D(0), va), Le(va, vb)), And(C("nested", C("enc",
                        vinverse, va, vb)), All(vn, Eq(C("width", C("enc", vinverse, va, vb, vn)),
                        Frac(Pow(Minus(vb, va), D(2)), Times(Times(va, vb), Pow(D(2), vn))))),
                        C("dyadic", C("integral", vinverse, va, vb))))),
                    "inverse is the interval extension [1/v, 1/u] of the reciprocal for 0 < u and u at most v.",
                    "These are Omega.Integral.reciprocal_enclosure and isDyadic_reciprocal."))));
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
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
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
