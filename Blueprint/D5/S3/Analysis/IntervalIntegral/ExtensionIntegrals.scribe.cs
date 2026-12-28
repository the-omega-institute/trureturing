using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalIntegral;

internal sealed class ExtensionIntegralsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals";

    public DocumentDefinition Create()
    {
        Formula vD = F.Id("D");
        Formula vF = F.Id("F");
        Formula vG = F.Id("G");
        Formula vM = F.Id("M");
        Formula va = F.Id("a");
        Formula vb = F.Id("b");
        Formula vc = F.Id("c");
        Formula vf = F.Id("f");
        Formula vg = F.Id("g");
        Formula vk = F.Id("k");
        Formula vm = F.Id("m");
        Formula vn = F.Id("n");
        Formula vx = F.Id("x");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The integral of an interval extension is a nested stream of rational intervals with a computed rate, and it is monotone, linear and additive up to overlap.",
            H("The integral of an interval extension"),
            Blocks(
                Paragraph(Text("An interval extension F on an interval D sends ordered rational intervals inside D to ordered rational intervals and smaller inputs to smaller values. It has a rate, which gives for every rational e > 0 a positive width such that inputs of at most that width have values of width at most e.")),
                Paragraph(Text("enc(F, a, b, n) cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F there. integral(F, a, b) reads these enclosures at computed levels. dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide, overlap(I, J) that they overlap at every level, and later(I) reads I one level later. at(F, x) is the value of F at [x, x].")),
                Paragraph(Text("Functions with irrational values at rational points are not covered. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("enclosures-nested-and-narrow", "enclosures_nested_and_narrow", "The enclosures are nested and their width is bounded",
                    All(Vars(vF, va, vb), If(And(Le(va, vb), C("inside", C("interval", va, vb),
                        vD)), And(C("nested", C("enc", vF, va, vb)), All(vM, If(C("linearWidth", vF,
                        vM), All(vn, Le(C("width", C("enc", vF, va, vb, vn)), Frac(Times(vM,
                        Pow(Minus(vb, va), D(2))), Pow(D(2), vn))))))))),
                    "linearWidth(F, M) says that for ordered intervals inside D the width of F is at most M times the width of the interval.",
                    "These are Omega.Integral.nested_enclosure and abs_width_enclosure_le_factor."),
                Law("integral-is-interval-stream", "integral_is_interval_stream", "The integral is an interval stream",
                    All(Vars(vF, va, vb), If(And(Le(va, vb), C("inside", C("interval", va, vb),
                        vD)), And(C("dyadic", C("integral", vF, va, vb)), C("modulus", C("level", vF,
                        va, vb), C("enc", vF, va, vb))))),
                    "level(F, a, b) computes from the rate of F a number of halvings for every rational error.",
                    "These are Omega.Integral.isDyadic_integral and modulus_enclosure."),
                Law("extension-has-rational-point-values", "extension_has_rational_point_values", "The function of an interval extension",
                    All(Vars(vF, vx), If(C("inside", C("interval", vx, vx), vD), Eq(C("at", vF,
                        vx), C("interval", C("lower", C("at", vF, vx)), C("lower", C("at", vF, vx)))))),
                    "So an interval extension exists only for a function that has rational values at the rational points of D.",
                    "This is Omega.Integral.Extension.same_point."),
                Law("integral-monotone", "integral_monotone", "The integral is monotone",
                    All(Vars(vF, vG, vf, vg, va, vb), If(And(Le(va, vb), C("inside", C("interval",
                        va, vb), vD), C("extends", vF, vf, va, vb), C("extends", vG, vg, va, vb),
                        All(vx, If(And(Le(va, vx), Le(vx, vb)), Le(C("f", vx), C("g", vx))))),
                        All(Vars(vk, vm), Le(C("lower", C("integral", vF, va, vb), vk), C("upper",
                        C("integral", vG, va, vb), vm))))),
                    "extends(F, f, a, b) says that F contains the value f(x) at every rational x between a and b.",
                    "This is Omega.Integral.integral_mono."),
                Law("integral-depends-on-point-values", "integral_depends_on_point_values", "The integral depends on the function only",
                    All(Vars(vF, vG, vf, va, vb), If(And(Le(va, vb), C("inside", C("interval", va,
                        vb), vD), C("extends", vF, vf, va, vb), C("extends", vG, vf, va, vb)),
                        C("overlap", C("integral", vF, va, vb), C("integral", vG, va, vb)))),
                    "extends(F, f, a, b) says that F contains the value f(x) at every rational x between a and b.",
                    "This is Omega.Integral.integral_unique."),
                Law("integral-linear", "integral_linear", "The integral is linear",
                    All(Vars(vF, vG, va, vb), If(And(Le(va, vb), C("inside", C("interval", va, vb),
                        vD)), And(C("dyadic", Plus(C("later", C("integral", vF, va, vb)), C("later",
                        C("integral", vG, va, vb)))), C("overlap", C("integral", Plus(vF, vG), va, vb),
                        Plus(C("later", C("integral", vF, va, vb)), C("later", C("integral", vG, va,
                        vb)))), All(vc, C("overlap", C("integral", Times(vc, vF), va, vb), Times(vc,
                        C("integral", vF, va, vb))))))),
                    "Sums and multiples of sequences are formed at every level. The number c is rational and may be negative.",
                    "These are Omega.Integral.integral_add and integral_smul."),
                Law("integral-additive", "integral_additive", "The integral is additive",
                    All(Vars(vF, va, vc, vb), If(And(Le(va, vc), Le(vc, vb), C("inside",
                        C("interval", va, vb), vD)), And(C("dyadic", Plus(C("later", C("integral", vF,
                        va, vc)), C("later", C("integral", vF, vc, vb)))), C("overlap", C("integral",
                        vF, va, vb), Plus(C("later", C("integral", vF, va, vc)), C("later",
                        C("integral", vF, vc, vb))))))),
                    "The cut point c is rational and may agree with a or b.",
                    "This is Omega.Integral.integral_cut."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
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
