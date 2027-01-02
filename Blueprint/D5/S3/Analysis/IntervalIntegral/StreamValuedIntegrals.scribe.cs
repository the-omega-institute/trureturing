using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalIntegral;

internal sealed class StreamValuedIntegralsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals";

    public DocumentDefinition Create()
    {
        Formula va = F.Id("a");
        Formula vb = F.Id("b");
        Formula vc = F.Id("c");
        Formula ve = F.Id("e");
        Formula vf = F.Id("f");
        Formula vn = F.Id("n");
        Formula vp = F.Id("p");
        Formula vu = F.Id("u");
        Formula vw = F.Id("w");
        Formula vx = F.Id("x");
        Formula vy = F.Id("y");
        Formula vD = F.Id("D");
        Formula vE = F.Id("E");
        Formula vF = F.Id("F");
        Formula vG = F.Id("G");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Functions on a rational interval whose values are sequences of rational intervals: values at real numbers, integrals as computed interval sequences, linearity, additivity and comparison by integrals.",
            H("Integrals of functions with irrational values"),
            Blocks(
                Paragraph(Text("A stream extension F on a rational interval D is a sequence of monotone interval maps F(n), each with values inside those of the preceding one, and a computed rate at which the values become narrow for narrow intervals and large n. The value F(p) at a rational point p of D is the sequence of the intervals F(n)([p, p]). It may have no rational member. inside(I, J) says that the interval I lies in J, and mem(x, I) that the number x lies in I.")),
                Paragraph(Text("dyadic(x) says that the intervals x(k) are ordered, nested and at most 2^-k wide, overlap(x, y) that x(k) and y(k) meet at every level k, and within(x, D) that all intervals x(k) lie in D. Real numbers are compared by overlap. late(x) reads x one level later, so that a sum of two such sequences is again at most 2^-k wide.")),
                Paragraph(Text("enc(F, a, b) is the sequence of enclosures of the integral from a to b: level n cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F(n) there. integral(F, a, b) reads these enclosures at computed levels.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("values-at-streams", "values_at_streams", "Values at numbers given by intervals",
                    And(All(Vars(vF, vx), If(And(C("dyadic", vx), C("within", vx, vD)), C("dyadic",
                    C("eval", vF, vx)))), All(Vars(vF, vG, vx, vy), If(And(All(vp, If(C("mem", vp,
                    vD), C("overlap", C("F", vp), C("G", vp)))), C("ordered", vx), C("ordered",
                    vy), C("within", vx, vD), C("within", vy, vD), C("overlap", vx, vy)),
                    C("overlap", C("along", vF, vx), C("along", vG, vy))))),
                    "along(F, x) is the sequence F(n)(x(n)), and eval(F, x) reads it at levels computed from the rate.",
                    "These are Omega.Integral.StreamExtension.isDyadic_eval and overlap_along."),
                Law("integral-is-interval-stream", "integral_is_interval_stream", "The integral is a sequence of intervals of stated width",
                    All(Vars(vF, va, vb), If(And(Le(va, vb), C("inside", C("interval", va, vb),
                    vD)), And(C("dyadic", C("integral", vF, va, vb)), C("nested", C("enc", vF, va,
                    vb)), All(Vars(ve, vn), If(And(Lt(D(0), ve), Le(C("level", vF, va, vb, ve),
                    vn)), Le(C("width", C("enc", vF, va, vb, vn)), ve)))))),
                    "level(F, a, b, e) is computed from the rate of F.",
                    "These are Omega.Integral.StreamExtension.isDyadic_integral, nested_enclosure and modulus_enclosure."),
                Law("integral-linear", "integral_linear", "The integral is linear up to overlap",
                    All(Vars(vF, vG, va, vb), If(And(Le(va, vb), C("inside", C("interval", va, vb),
                    vD)), And(C("dyadic", Plus(C("late", C("integral", vF, va, vb)), C("late",
                    C("integral", vG, va, vb)))), C("overlap", C("integral", Plus(vF, vG), va, vb),
                    Plus(C("late", C("integral", vF, va, vb)), C("late", C("integral", vG, va,
                    vb)))), All(vc, C("overlap", C("integral", Times(vc, vF), va, vb), Times(vc,
                    C("integral", vF, va, vb))))))),
                    "The factor c is a rational number of either sign.",
                    "These are Omega.Integral.StreamExtension.integral_add and integral_smul."),
                Law("integral-additive", "integral_additive", "The integral is additive in the interval",
                    All(Vars(vF, va, vc, vb), If(And(Le(va, vc), Le(vc, vb), C("inside",
                    C("interval", va, vb), vD)), And(C("dyadic", Plus(C("late", C("integral", vF,
                    va, vc)), C("late", C("integral", vF, vc, vb)))), C("overlap", C("integral",
                    vF, va, vb), Plus(C("late", C("integral", vF, va, vc)), C("late", C("integral",
                    vF, vc, vb))))))),
                    "The point c is any rational number between a and b.",
                    "This is Omega.Integral.StreamExtension.integral_cut."),
                Law("values-compared-by-integrals", "values_compared_by_integrals", "The integrals over all subintervals compare the values",
                    All(Vars(vF, vG, va, vb), If(And(Lt(va, vb), C("inside", C("interval", va, vb),
                    vD), C("inside", C("interval", va, vb), vE)), And(Same(All(vx, If(C("mem", vx,
                    C("interval", va, vb)), C("atMost", C("F", vx), C("G", vx)))), All(Vars(vu,
                    vw), If(And(Le(va, vu), Le(vu, vw), Le(vw, vb)), C("atMost", C("enc", vF, vu,
                    vw), C("enc", vG, vu, vw))))), Same(All(vx, If(C("mem", vx, C("interval", va,
                    vb)), C("overlap", C("F", vx), C("G", vx)))), All(Vars(vu, vw), If(And(Le(va,
                    vu), Le(vu, vw), Le(vw, vb)), C("overlap", C("enc", vF, vu, vw), C("enc", vG,
                    vu, vw)))))))),
                    "F is given on D and G on E. atMost(x, y) says that at every level the lower end of x is at most the upper end of y.",
                    "These are Omega.Integral.StreamExtension.value_le_iff_enclosure_le and overlap_value_iff."),
                Law("rational-valued-case", "rational_valued_case", "The case of rational values at rational points",
                    And(All(Vars(vG, va, vb), If(And(Le(va, vb), C("inside", C("interval", va, vb),
                    vD)), C("overlap", C("integral", C("stream", vG), va, vb), C("integral", vG,
                    va, vb)))), All(vF, Same(Some(vG, All(vx, If(C("mem", vx, vD), C("overlap",
                    C("F", vx), C("G", vx))))), Some(vf, All(Vars(vx, vn), If(C("mem", vx, vD),
                    C("mem", C("f", vx), C("F", vx, vn)))))))),
                    "G runs through the interval extensions of functions with rational values at rational points, and stream(G) is G as a stream extension, with the same map at every level. f takes rational numbers to rational numbers.",
                    "These are Omega.Integral.StreamExtension.overlap_integral_ofExtension and exists_extension_iff."))));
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
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
