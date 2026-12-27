using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class PolynomialZerosDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/PolynomialZeros";

    public DocumentDefinition Create()
    {
        Formula vI = F.Id("I");
        Formula vJ = F.Id("J");
        Formula vK = F.Id("K");
        Formula vS = F.Id("S");
        Formula vU = F.Id("U");
        Formula vd = F.Id("d");
        Formula vk = F.Id("k");
        Formula vm = F.Id("m");
        Formula vp = F.Id("p");
        Formula vs = F.Id("s");
        Formula vt = F.Id("t");
        Formula vz = F.Id("z");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Halving an interval [l, r] encloses a zero of a rational polynomial in nested rational intervals of width exactly (r-l)/2^k, and all enclosures inside an interval on which the derivative keeps one strict sign overlap.",
            H("Zeros of rational polynomials by halving"),
            Blocks(
                Paragraph(Text("A polynomial p is a finite list of rational coefficients. rises(p, I) says that p is at most zero at the lower and at least zero at the upper end of I, and changes(p, I) that p or -p rises. halve(p, I) starts with I and keeps at every step a half in which p still changes its sign, and halve(p, I, k) is its interval at level k. dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide.")),
                Paragraph(Text("For x^2 - t x + d let disc(t, d) = t^2 - 4d. pair(t, d, S, U) says that S and U are ordered intervals at or below and at or above t/2, and that the polynomial falls through zero across S and rises through zero across U. No real number is constructed.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("halving-encloses-zero", "halving_encloses_zero", "Halving encloses a zero",
                    All(Vars(vp, vI), If(And(Le(C("lower", vI), C("upper", vI)), Le(C("val", vp,
                        C("lower", vI)), D(0)), Le(D(0), C("val", vp, C("upper", vI)))),
                        And(C("ordered", C("halve", vp, vI)), C("nested", C("halve", vp, vI)), All(vk,
                        And(Eq(C("width", C("halve", vp, vI, vk)), Frac(C("width", vI), Pow(D(2),
                        vk))), C("rises", vp, C("halve", vp, vI, vk)), C("mem", D(0), C("horner", vp,
                        C("halve", vp, vI, vk))))), All(vs, If(Le(C("width", vI), Pow(D(2), vs)),
                        C("dyadic", C("later", vs, C("halve", vp, vI)))))))),
                    "horner(p, I) is the interval value of p in nested form. If the value at the centre is zero, the halving keeps going with one half.",
                    "These are Omega.RatioInterval.Sequence.polynomial_enclosure and isDyadic_bisect."),
                Law("zero-enclosures-overlap", "zero_enclosures_overlap", "Two enclosures of a zero overlap",
                    All(Vars(vp, vK), If(Or(All(vz, If(C("mem", vz, vK), Lt(D(0), C("der", D(1),
                        vp, vz)))), All(vz, If(C("mem", vz, vK), Lt(C("der", D(1), vp, vz), D(0))))),
                        All(Vars(vI, vJ), If(And(C("ordered", vI), C("ordered", vJ), C("inside", vI,
                        vK), C("inside", vJ, vK), C("changes", vp, vI), C("changes", vp, vJ)),
                        All(Vars(vk, vm), C("overlap", C("I", vk), C("J", vm))))))),
                    "der(1, p, z) is the derivative at the rational point z. For a sequence I, ordered(I), inside(I, K) and changes(p, I) hold at every level. No level has to be matched with another one.",
                    "This is Omega.RatioInterval.Sequence.enclosures_overlap_of_derivativeAt."),
                Law("quadratic-zeros", "quadratic_zeros", "The two zeros of a quadratic polynomial",
                    All(Vars(vt, vd), And(Same(Le(D(0), C("disc", vt, vd)), Some(vI, C("changes",
                        C("quad", vt, vd), vI))), If(Le(D(0), C("disc", vt, vd)), All(Vars(vk, vm),
                        C("pair", vt, vd, C("low", vt, vd, vk), C("high", vt, vd, vm)))), All(vk,
                        And(Eq(C("width", C("low", vt, vd, vk)), Frac(Plus(D(1), C("disc", vt, vd)),
                        Pow(D(2), Plus(vk, D(1))))), Eq(C("width", C("high", vt, vd, vk)),
                        Frac(Plus(D(1), C("disc", vt, vd)), Pow(D(2), Plus(vk, D(1))))))), All(Vars(vS,
                        vU), If(C("pair", vt, vd, vS, vU), And(C("overlap", Plus(vS, vU), vt),
                        C("overlap", Times(vS, vU), vd)))))),
                    "quad(t, d) is the polynomial x^2 - t x + d. low(t, d, k) and high(t, d, m) are the halvings of intervals of width (1 + disc(t, d))/2 next to t/2.",
                    "These are Omega.RatioInterval.Quadratic.discriminant_nonneg_iff, pair_roots, width_roots, Pair.overlap_add and Pair.overlap_mul."),
                Law("quadratic-zeros-separate-iff", "quadratic_zeros_separate_iff", "When the two zeros separate",
                    All(Vars(vt, vd, vS, vU), If(C("pair", vt, vd, vS, vU), Same(Ne(C("disc", vt,
                        vd), D(0)), All(Vars(vk, vm), If(And(Le(C("sep", vt, vd, vS, vU), vk),
                        Le(C("sep", vt, vd, vS, vU), vm)), Lt(C("upper", C("halve", C("quad", vt, vd),
                        vS, vk)), C("lower", C("halve", C("quad", vt, vd), vU, vm)))))))),
                    "sep(t, d, S, U) is a number of steps computed from the discriminant and the widths of S and U. S is halved for the negated polynomial, which rises across S.",
                    "This is Omega.RatioInterval.Quadratic.Pair.separated_iff."),
                Law("quadratic-enclosures-overlap", "quadratic_enclosures_overlap", "Enclosures of the same zero overlap",
                    All(Vars(vt, vd, vI, vJ), If(And(C("ordered", vI), C("ordered", vJ),
                        C("changes", C("quad", vt, vd), vI), C("changes", C("quad", vt, vd), vJ)),
                        And(If(And(Le(vt, Times(D(2), C("lower", vI))), Le(vt, Times(D(2), C("lower",
                        vJ)))), C("overlap", vI, vJ)), If(And(Le(Times(D(2), C("upper", vI)), vt),
                        Le(Times(D(2), C("upper", vJ)), vt)), C("overlap", vI, vJ))))),
                    "The two clauses concern the greater and the smaller zero.",
                    "These are Omega.RatioInterval.Quadratic.overlap_above and overlap_below."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Frac(Formula top, Formula bottom) => new Formula.Fraction(top, bottom);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
