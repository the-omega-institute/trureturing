using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class DyadicLevelShiftsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/DyadicLevelShifts";

    public DocumentDefinition Create()
    {
        Formula I = F.Id("I");
        Formula J = F.Id("J");
        Formula c = F.Id("c");
        Formula e = F.Id("e");
        Formula f = F.Id("f");
        Formula g = F.Id("g");
        Formula k = F.Id("k");
        Formula m = F.Id("m");
        Formula n = F.Id("n");
        Formula s = F.Id("s");
        Formula t = F.Id("t");
        Formula mu = F.Id("mu");
        Formula N = F.Id("N");
        Formula X = F.Id("S");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Sharp level shifts keep sums, products and inverses at interval widths up to 2^-k.",
            H("Level shifts for sequences of rational intervals"),
            Blocks(
                Paragraph(Text("An interval has two endpoints, which are exact finite ratios and are compared by value. A sequence I assigns to each natural number k, its level, an interval I(k) with endpoints lower(I, k) and upper(I, k). It is ordered when each lower endpoint is at most the upper one, and nested when every later interval lies inside every earlier one. The width of an interval is its upper minus its lower endpoint. The condition rate(I) says that the width of I(k) has absolute value at most 2^-k at every level k, and dyadic(I) says that I is ordered and nested and satisfies rate(I).")),
                Paragraph(Text("The sequence sample(f, I) has level f(k) of I as its level k, and later(t, I) has level k + t of I as its level k. Sums, products, reflections and inverses of sequences are formed level by level with interval arithmetic, and the inverse uses 1/0 = 0. The magnitude mag(I, k) is the larger absolute value of the two endpoints at level k. Two sequences overlap when at every level each lower endpoint is at most the other upper endpoint.")),
                Paragraph(Text("All other letters stand for natural numbers, except that c and e are ratios. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("sampling-reaches-dyadic-rate", "sampling_reaches_dyadic_rate", "Sampling reaches the dyadic rate",
                    All(Vars(I, f), If(And(C("ordered", I), C("nested", I), All(k, Le(Abs(C("width", I, C("f", k))), Half(k)))),
                        C("dyadic", C("sample", C("runningMax", f), I)))),
                    "Here width(I, j) is the width of I(j), and runningMax(f) sends k to the maximum of f(0), …, f(k). The chosen levels f(k) may come in any order.",
                    "This is Omega.RatioInterval.Sequence.isDyadic_sample_runningMax."),
                Law("overlap-after-sampling", "overlap_after_sampling", "Sampling keeps the overlap",
                    All(Vars(I, J, f, g), If(And(C("nested", I), C("nested", J), C("overlap", I, J)),
                        C("overlap", C("sample", f, I), C("sample", g, J)))),
                    "The two sequences may be read at different levels, in any order. In particular the level shifts of the theorems below keep overlapping sequences overlapping.",
                    "This is Omega.RatioInterval.Sequence.overlap_sample."),
                Law("dyadic-rate-moduli", "dyadic_rate_moduli", "The moduli of all sequences with the dyadic rate",
                    And(All(mu, Same(All(I, If(C("rate", I), C("modulus", mu, I))),
                            All(e, If(Lt(D(0), e), Le(Half(C("mu", e)), e))))),
                        All(I, If(C("rate", I), C("modulus", F.Id("denPred"), I)))),
                    "The condition modulus(μ, I) says that for every ratio e > 0 and every level k ≥ μ(e) the width of I(k) has absolute value at most e, and mu is written for μ. The function denPred sends a ratio to the predecessor of its denominator.",
                    "These are Omega.RatioInterval.Sequence.modulus_of_dyadicRate_iff and modulus_of_dyadicRate."),
                Law("sum-level-shift", "sum_level_shift", "A sum needs one more level, and one is enough",
                    And(All(c, C("dyadic", C("const", c))),
                        All(I, If(C("dyadic", I), C("dyadic", Neg(I)))),
                        All(Vars(I, J), If(And(C("dyadic", I), C("dyadic", J)), C("dyadic", Plus(C("later", D(1), I), C("later", D(1), J))))),
                        C("dyadic", X),
                        All(Vars(k, m, n), If(Le(m, k), And(Lt(Half(k), C("width", Plus(C("S", m), C("S", n)))),
                            Lt(Half(k), C("width", Plus(C("S", n), C("S", m)))))))),
                    "The sequence const(c) has the interval [c, c] at every level, and S is the sequence with S(k) = [0, 2^-k]. The last clause shows that no level m ≤ k of one summand will do for level k of the sum, whatever level n of the other summand is used.",
                    "These are Omega.RatioInterval.Sequence.isDyadic_const, isDyadic_neg, isDyadic_add, isDyadic_shrinking and add_shrinking_early_too_wide."),
                Law("product-level-shift", "product_level_shift", "The level shifts of a product",
                    All(Vars(I, J), If(And(C("dyadic", I), C("dyadic", J)),
                        And(All(Vars(s, t), If(And(Le(C("mag", I, Plus(t, D(1))), Pow(D(2), s)), Le(C("mag", J, Plus(s, D(1))), Pow(D(2), t))),
                                C("dyadic", Times(C("later", Plus(t, D(1)), I), C("later", Plus(s, D(1)), J))))),
                            C("dyadic", Times(C("later", Plus(C("e", J), D(1)), I), C("later", Plus(C("e", I), D(1)), J)))))),
                    "The number e(I) is the absolute value of the numerator of mag(I, 0), so that every magnitude of I is at most 2^e(I). Each factor is shifted by the exponent of the other one plus one.",
                    "These are Omega.RatioInterval.Sequence.isDyadic_mul and isDyadic_mul_magnitudeLevel."),
                Law("product-shift-sharp", "product_shift_sharp", "The level shifts of a product cannot be smaller",
                    All(Vars(s, t), And(C("dyadic", C("B", s)), All(k, Le(C("mag", C("B", s), k), Pow(D(2), s))),
                        All(Vars(k, m, n), If(Lt(D(0), Plus(k, Plus(s, t))),
                            And(If(Le(m, Plus(k, t)), Lt(Half(k), C("width", Times(C("B", s, m), C("B", t, n))))),
                                If(Le(m, Plus(k, s)), Lt(Half(k), C("width", Times(C("B", s, n), C("B", t, m)))))))))),
                    "The sequence B(s) has the interval B(s, j) = [2^s - 2^-j, 2^s] at level j. The condition excludes only the case k = s = t = 0. By the previous theorem level k + t + 1 of the first factor and level k + s + 1 of the second are enough, so for these sequences the shifts are the smallest possible.",
                    "These are Omega.RatioInterval.Sequence.isDyadic_below, magnitude_below_le and mul_below_early_too_wide."),
                Law("inverse-level-shift", "inverse_level_shift", "The level shift of an inverse",
                    All(Vars(I, N), If(C("dyadic", I),
                        And(All(t, If(Grp(Seq(Open, Or(Le(Half(t), C("lower", I, N)), Le(C("upper", I, N), Neg(Half(t)))), Close)),
                                And(C("avoidsZero", C("inverse", C("sample", C("level", N, t), I))), C("dyadic", C("inverse", C("sample", C("level", N, t), I)))))),
                            If(C("avoidsZeroAt", I, N),
                                And(C("avoidsZero", C("inverse", C("sample", C("level", N, C("gap", I, N)), I))), C("dyadic", C("inverse", C("sample", C("level", N, C("gap", I, N)), I)))))))),
                    "The function level(N, t) sends k to max(N, k + 2t). The condition avoidsZeroAt(I, N) says that both endpoints of I(N) are positive or both are negative, and avoidsZero requires this at every level. The number gap(I, N) is the larger of the predecessors of the two denominators of I(N).",
                    "These are Omega.RatioInterval.Sequence.isDyadic_inv and isDyadic_inv_gapLevel."),
                Law("inverse-shift-sharp", "inverse_shift_sharp", "The level shift of an inverse cannot be smaller",
                    All(t, And(C("dyadic", C("A", t)), All(Vars(k, m), If(And(Le(D(2), Plus(k, t)), Lt(m, C("level", D(0), t, k))),
                        Lt(Half(k), C("width", C("inverse", C("A", t, m)))))))),
                    "The sequence A(t) has the interval A(t, j) = [2^-t, 2^-t + 2^-j] at level j, and level(0, t, k) = k + 2t. All intervals of A(t) lie at distance 2^-t from zero, so the previous theorem applies with N = 0 and gives the level k + 2t.",
                    "These are Omega.RatioInterval.Sequence.isDyadic_above and inv_above_too_wide."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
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
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula Abs(Formula body) => new Formula.Absolute(body);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    /// <summary>The power of two with negated exponent.</summary>
    private static Formula Half(Formula exponent) => Pow(D(2), Neg(exponent));

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
