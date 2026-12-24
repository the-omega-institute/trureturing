using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class HausdorffMomentIntervalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analysis/HausdorffMomentInterval.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/hausdorff1923momentprobleme");

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula N { get; } = F.Id("N");

    private static Formula S { get; } = F.Id("s");

    private static Formula I { get; } = F.Id("i");

    private static Formula J { get; } = F.Id("j");

    private static Formula K { get; } = F.Id("k");

    private static Formula M { get; } = F.Id("m");

    private static Formula C { get; } = F.Id("c");

    private static Formula P { get; } = F.Id("p");

    private static Formula Q { get; } = F.Id("q");

    private static Formula Indeterminate { get; } = F.Id("X");

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Measures { get; } = Seq(Op("Measure"), Open, Reals, Close);

    private static Formula Polynomials { get; } = Seq(Reals, OpenBracket, Indeterminate, CloseBracket);

    private static Formula Term(Formula order) => Subscript(M, order);

    private static Formula NMinusS { get; } = Seq(N, Sp, Minus, Sp, S);

    private static Formula Choose(Formula total, Formula chosen) => Seq(Op("choose"), Pair(total, chosen));

    private static Formula WeightOf(Formula sequence, Formula level, Formula index) =>
        Seq(Subscript(F.Id("w"), sequence), Pair(level, index));

    private static Formula Weight(Formula level, Formula index) => WeightOf(M, level, index);

    private static Formula Functional(Formula polynomial) => Seq(Subscript(F.Id("L"), M), Open, polynomial, Close);

    private static Formula Basis(Formula variable) =>
        Seq(Superscript(Seq(Open, D(1), Sp, Plus, Sp, variable, Close), NMinusS), Sp,
            Superscript(Seq(Open, D(1), Sp, Minus, Sp, variable, Close), S));

    private static Formula Approximant { get; } = Subscript(Alpha, Seq(M, Comma, N));

    private static Formula Level { get; } = Subscript(Sum, Seq(S, Sp, Le, Sp, N));

    private static Formula MassAt { get; } =
        Fraction(Seq(Choose(N, S), Sp, Weight(N, S)), Superscript(D(2), N));

    private static Formula Point { get; } = Seq(D(1), Sp, Minus, Sp, Fraction(Seq(D(2), S), N));

    private static Formula ApproximantMoment { get; } =
        Seq(Level, Sp, MassAt, Sp, Superscript(Seq(Open, Point, Close), K));

    private static Formula Integral(Formula integrand, Formula measure) =>
        Seq(Int, Sp, integrand, Sp, F.Id("d"), measure, Open, Q, Close);

    private static Formula Moment(Formula measure) => Integral(Superscript(Q, K), measure);

    private static Formula Mass(Formula measure, Formula set) => Seq(measure, Open, set, Close);

    private static Formula Finite(Formula measure) => Seq(Mass(measure, Reals), Sp, Lt, Sp, Infty);

    private static Formula MassOne { get; } = Seq(Mass(Mu, Reals), Sp, Eq, Sp, D(1));

    private static Formula Carried(Formula measure) =>
        Seq(Mass(measure, Seq(Reals, Sp, Setminus, Sp, OpenBracket, Minus, D(1), Comma, Sp, D(1), CloseBracket)),
            Sp, Eq, Sp, D(0));

    private static Formula HasMoments { get; } =
        Seq(Open, ForallOrder, Moment(Mu), Sp, Eq, Sp, Term(K), Close);

    private static Formula ForallSequence => Seq(Forall, Sp, M, Colon, Naturals, Sp, To, Sp, Reals, Comma, Esc);

    private static Formula ForallOrder => Seq(Forall, Sp, K, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula ForallLevel => Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Esc);

    private static Formula ForallIndices => Seq(Forall, Sp, N, Comma, Sp, S, Sp, InMacro, Sp, Naturals, Comma, Esc);

    private static Formula ForallMeasure => Seq(Forall, Sp, Mu, Sp, InMacro, Sp, Measures, Comma, Esc);

    private static Formula Nonneg { get; } =
        Seq(Open, Forall, Sp, N, Comma, Sp, S, Sp, InMacro, Sp, Naturals, Comma, Sp,
            S, Sp, Le, Sp, N, Sp, Implies, Sp, D(0), Sp, Le, Sp, Weight(N, S), Close);

    private static Formula Represents(Formula total) =>
        Seq(total, Sp, Land, Sp, Carried(Mu), Sp, Land, Sp, HasMoments);

    private static Formula OfMoments(Formula conclusion) =>
        Seq(ForallSequence, ForallMeasure,
            Finite(Mu), Sp, Implies, Sp, Carried(Mu), Sp, Implies, Sp, HasMoments, Sp, Implies, Esc, conclusion);

    private static Formula Unique { get; } = Seq(Exists, Bang, Sp, Mu, Sp, InMacro, Sp, Measures, Comma, Sp);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A real sequence m is the moment sequence of a finite measure carried by [-1, 1] exactly when the "
        + "functional sending X^k to m_k is nonnegative on every (1 + X)^(N-s) (1 - X)^s; the measure is unique, "
        + "and it is a probability measure exactly when m_0 = 1.",
        H("The Hausdorff moment theorem on [-1, 1]"),
        Blocks(
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-weight"),
                DeclarationHandle.Create(Prefix + "momentWeight"),
                H("Weights of a sequence"),
                StatementSource.FromAuthor(Disp(Seq(
                    Weight(N, S), Sp, Eq, Sp,
                    Subscript(Sum, Seq(I, Sp, Le, Sp, NMinusS)), Sp,
                    Subscript(Sum, Seq(J, Sp, Le, Sp, S)), Sp,
                    Choose(NMinusS, I), Sp, Choose(S, J), Sp,
                    Superscript(Seq(Open, Minus, D(1), Close), J), Sp, Term(Seq(I, Sp, Plus, Sp, J))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a real sequence m_0, m_1, ... and natural numbers N and s the weight w_m(N, s) is "
                        + "obtained from the polynomial (1 + q)^(N-s) (1 - q)^s by expanding it in powers of q "
                        + "and replacing every q^k by m_k. The difference N - s is taken in the natural "
                        + "numbers; the theorems below use the weights with s <= N. For N = 2 the three "
                        + "weights are m_0 + 2 m_1 + m_2, m_0 - m_2 and m_0 - 2 m_1 + m_2.")),
                    Paragraph(Text(
                        "Checked by hand and not part of the formal statement: for the sequence "
                        + "1, 0, 0, 0, ... every weight is 1. For the sequence 1, 0, 1, 0, 1, ... and N >= 1 "
                        + "the weights at s = 0 and s = N are 2^(N-1) and all others are 0."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-functional"),
                DeclarationHandle.Create(Prefix + "momentFunctional"),
                H("Moment functional"),
                StatementSource.FromAuthor(Disp(Seq(
                    Subscript(F.Id("L"), M), Colon, Polynomials, Sp, To, Sp, Reals, Comma, Quad, Sp,
                    Functional(P), Sp, Eq, Sp, Subscript(Sum, K), Sp, Subscript(P, K), Sp, Term(K)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The real linear functional L_m on real polynomials takes the polynomial with the "
                    + "coefficients p_k to the finite sum of the numbers p_k m_k. For the moments of a finite "
                    + "measure carried by [-1, 1] it is integration against the measure, as shown below."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-functional-monomial"),
                DeclarationHandle.Create(Prefix + "momentFunctional_C_mul_X_pow"),
                H("Value at a monomial with a coefficient"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, Forall, Sp, C, Sp, InMacro, Sp, Reals, Comma, Esc, ForallOrder, Esc,
                    Functional(Seq(C, Sp, Superscript(Indeterminate, K))), Sp, Eq, Sp, C, Sp, Term(K)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The functional takes c X^k to c m_k. Together with linearity this determines it."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-functional-power"),
                DeclarationHandle.Create(Prefix + "momentFunctional_X_pow"),
                H("Value at a power"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, ForallOrder, Esc,
                    Functional(Superscript(Indeterminate, K)), Sp, Eq, Sp, Term(K)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The functional takes X^k to m_k, the case c = 1 of the preceding statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-weight-functional"),
                DeclarationHandle.Create(Prefix + "momentWeight_eq_momentFunctional"),
                H("The weights are values of the moment functional"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, ForallIndices,
                    Weight(N, S), Sp, Eq, Sp, Functional(Basis(Indeterminate))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Expand (1 + X)^(N-s) and (1 - X)^s by the binomial theorem, multiply out and apply the "
                    + "functional term by term. All identities between the weights below are images of "
                    + "polynomial identities under L_m."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-weight-zero"),
                DeclarationHandle.Create(Prefix + "momentWeight_zero_zero"),
                H("The first weight"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, Weight(D(0), D(0)), Sp, Eq, Sp, Term(D(0))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For N = s = 0 the polynomial is 1 and the weight is m_0. So m_0 >= 0 is one of the "
                    + "conditions of the moment theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-weight-scale"),
                DeclarationHandle.Create(Prefix + "momentWeight_const_mul"),
                H("Scaling the sequence"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, Forall, Sp, C, Sp, InMacro, Sp, Reals, Comma, Esc, ForallIndices,
                    WeightOf(Seq(C, M), N, S), Sp, Eq, Sp, C, Sp, Weight(N, S)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Here c m is the sequence with the terms c m_k. The weights are linear in the sequence. "
                    + "The proof of existence uses this to divide a sequence with m_0 > 0 by m_0."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-weight-sum"),
                DeclarationHandle.Create(Prefix + "sum_choose_mul_momentWeight"),
                H("Total mass of a level"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, ForallLevel,
                    Level, Sp, Choose(N, S), Sp, Weight(N, S), Sp, Eq, Sp, Superscript(D(2), N), Sp, Term(D(0))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Apply the functional to the binomial expansion of ((1 + X) + (1 - X))^N = 2^N. The "
                    + "identity holds for every real sequence, with weights of any sign."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-approximant"),
                DeclarationHandle.Create(Prefix + "approximant"),
                H("Discrete approximating measures"),
                StatementSource.FromAuthor(Disp(Seq(
                    Approximant, Sp, Eq, Sp, Level, Sp,
                    Op("ofReal"), Open, MassAt, Close, Sp, Subscript(DeltaLower, Point)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The measure alpha_(m,N) puts the mass choose(N, s) w_m(N, s)/2^N at the point "
                        + "1 - 2s/N for s = 0, ..., N; delta_x is the unit point mass at x, and ofReal replaces a "
                        + "negative number by 0. For N = 0 the quotient 2s/N is 0 by the convention for division by "
                        + "zero, and the measure is the mass m_0 at the point 1 when m_0 >= 0.")),
                    Paragraph(Text(
                        "Checked by hand and not part of the formal statement: for the sequence "
                        + "1, 0, 1, 0, 1, ... and N >= 1 the measure has mass 1/2 at 1 and 1/2 at -1. For the "
                        + "sequence 1, 0, 0, 0, ... it is the law of the mean of N independent fair signs, "
                        + "which concentrates at 0 as N grows."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-approximant-finite"),
                DeclarationHandle.Create(Prefix + "isFiniteMeasure_approximant"),
                H("The approximating measures are finite"),
                StatementSource.FromAuthor(Disp(Seq(ForallSequence, ForallLevel, Finite(Approximant)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The measure is a finite sum of finite point masses. No sign condition is needed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-approximant-carried"),
                DeclarationHandle.Create(Prefix + "ae_mem_Icc_approximant"),
                H("The approximating measures are carried by [-1, 1]"),
                StatementSource.FromAuthor(Disp(Seq(ForallSequence, ForallLevel, Carried(Approximant)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For s <= N the point 1 - 2s/N lies in [-1, 1]. In the displays a measure is carried by "
                    + "[-1, 1] when the complement of the interval has measure zero; this is how the Lean "
                    + "statement that almost every q lies in [-1, 1] is written out."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-approximant-moment"),
                DeclarationHandle.Create(Prefix + "integral_pow_approximant"),
                H("Moments of the approximating measures"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, Nonneg, Sp, Implies, Esc,
                    Forall, Sp, N, Comma, Sp, K, Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Moment(Approximant), Sp, Eq, Sp, ApproximantMoment))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The integral against a finite sum of point masses is the sum of the values times the "
                    + "masses. Nonnegative weights are needed because ofReal replaces negative masses by zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-approximant-mass"),
                DeclarationHandle.Create(Prefix + "approximant_real_univ"),
                H("Total mass of the approximating measures"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, Nonneg, Sp, Implies, Esc, ForallLevel,
                    Op("toReal"), Open, Mass(Approximant, Reals), Close, Sp, Eq, Sp, Term(D(0))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "This is the moment formula for k = 0 together with the total mass of a level. In "
                    + "particular all approximating measures of a sequence with m_0 = 1 and nonnegative weights "
                    + "are probability measures."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-approximant-limit"),
                DeclarationHandle.Create(Prefix + "tendsto_integral_pow_approximant"),
                H("The moments of the approximating measures converge"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, Nonneg, Sp, Implies, Esc, ForallOrder, Esc,
                    Subscript(Lim, Seq(N, Sp, To, Sp, Infty)), Sp, Moment(Approximant), Sp, Eq, Sp, Term(K)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The k-th moment of alpha_(m,N) is L_m(B_(N,k)) for the polynomial B_(N,k), the sum over "
                        + "s <= N of choose(N, s) 2^(-N) (1 - 2s/N)^k (1 + X)^(N-s) (1 - X)^s. One has "
                        + "B_(N,0) = 1, and for N >= 1 "
                        + "B_(N,k+1) = X B_(N,k) + N^(-1) (1 - X^2) B_(N,k)', because "
                        + "(1 - X^2) times the derivative of (1 + X)^(N-s) (1 - X)^s is N (1 - 2s/N - X) times this "
                        + "product.")),
                    Paragraph(Text(
                        "By induction on k, every linear functional on polynomials takes B_(N,k) to a "
                        + "sequence in N that converges to its value at X^k: the term with the factor N^(-1) "
                        + "is N^(-1) times a convergent sequence. No bound on m is used. For k = 2 the "
                        + "recursion gives the moment (1 - 1/N) m_2 + m_0/N."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-functional-integral"),
                DeclarationHandle.Create(Prefix + "momentFunctional_eq_integral"),
                H("The moment functional of a measure is integration"),
                StatementSource.FromAuthor(Disp(OfMoments(Seq(
                    Forall, Sp, P, Sp, InMacro, Sp, Polynomials, Comma, Esc,
                    Functional(P), Sp, Eq, Sp, Integral(Seq(P, Open, Q, Close), Mu))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If m is the moment sequence of a finite measure carried by [-1, 1], the functional and the "
                    + "integral agree on every power, and both are linear. Finiteness and the support condition "
                    + "make every polynomial integrable."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-weight-integral"),
                DeclarationHandle.Create(Prefix + "momentWeight_eq_integral"),
                H("The weights of a measure as integrals"),
                StatementSource.FromAuthor(Disp(OfMoments(Seq(
                    ForallIndices, Weight(N, S), Sp, Eq, Sp, Integral(Basis(Q), Mu))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For the moments of a finite measure carried by [-1, 1] the weight w_m(N, s) is the integral "
                    + "of (1 + q)^(N-s) (1 - q)^s."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-weight-nonneg"),
                DeclarationHandle.Create(Prefix + "momentWeight_nonneg"),
                H("The weights of a measure are nonnegative"),
                StatementSource.FromAuthor(Disp(OfMoments(Seq(
                    ForallIndices, D(0), Sp, Le, Sp, Weight(N, S))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "On [-1, 1] both 1 + q and 1 - q are nonnegative. The support condition cannot be dropped: "
                    + "the point mass at 2 has m_0 = 1 and m_2 = 4, so its weight at N = 2, s = 1 is "
                    + "m_0 - m_2 = -3. This example is checked by hand and not part of the formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-unique"),
                DeclarationHandle.Create(Prefix + "measure_eq_of_moments_eq"),
                H("The moments determine the measure"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Mu, Comma, Sp, Nu, Sp, InMacro, Sp, Measures, Comma, Esc,
                    Finite(Mu), Sp, Implies, Sp, Finite(Nu), Sp, Implies, Sp,
                    Carried(Mu), Sp, Implies, Sp, Carried(Nu), Sp, Implies, Esc,
                    Open, ForallOrder, Moment(Mu), Sp, Eq, Sp, Moment(Nu), Close, Sp, Implies, Sp,
                    Mu, Sp, Eq, Sp, Nu))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Two finite measures carried by [-1, 1] with the same moments give the same integral to "
                    + "every polynomial. By the Weierstrass theorem a bounded continuous function f is within "
                    + "any epsilon > 0 of a polynomial uniformly on [-1, 1], so the integrals of f differ by at most "
                    + "epsilon times the sum of the two total masses. Hence they are equal, and a finite measure "
                    + "on the real line is determined by the integrals of the bounded continuous functions."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-existence"),
                DeclarationHandle.Create(Prefix + "exists_measure_of_momentWeight_nonneg"),
                H("Nonnegative weights come from a measure"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, Nonneg, Sp, Implies, Esc,
                    Exists, Sp, Mu, Sp, InMacro, Sp, Measures, Comma, Sp, Represents(Finite(Mu))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Let m_0 = 1 first. The measures alpha_(m,N) are then probability measures on the "
                        + "compact interval [-1, 1]. The probability measures on a compact metric space form a "
                        + "compact space for weak convergence, so a limit along an ultrafilter exists. Each "
                        + "power q^k is continuous and bounded on the interval, so the moments pass to the "
                        + "limit, and by the convergence of the moments the limit has the moments m_k.")),
                    Paragraph(Text(
                        "If m_0 > 0, apply this to the sequence m_k/m_0 and multiply the measure by m_0. If "
                        + "m_0 = 0, every alpha_(m,N) has total mass zero, so all its moments vanish, hence "
                        + "m = 0 and the zero measure has these moments."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-criterion"),
                DeclarationHandle.Create(Prefix + "exists_measure_iff_momentWeight_nonneg"),
                H("Moment sequences on [-1, 1]"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence,
                    Open, Exists, Sp, Mu, Sp, InMacro, Sp, Measures, Comma, Sp, Represents(Finite(Mu)), Close, Esc,
                    Iff, Sp, Nonneg))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "A real sequence is the moment sequence of a finite measure carried by [-1, 1] exactly "
                        + "when w_m(N, s) >= 0 for all s <= N. The statement is Hausdorff's and is cited here "
                        + "from his paper of 1923. It is often "
                        + "given for the interval [0, 1] and the polynomials t^(N-s) (1 - t)^s; the substitution "
                        + "q = 2t - 1 turns these into 2^(-N) (1 + q)^(N-s) (1 - q)^s.")),
                    Paragraph(Text(
                        "Only the statement of the criterion and the uniqueness of the measure are taken from the "
                        + "source. The Lean proof is the repository's own and not a transcription: existence uses the "
                        + "discrete measures alpha_(m,N) and weak compactness, uniqueness uses polynomial approximation.")),
                    Paragraph(Text(
                        "Examples checked by hand and not part of the formal statement. The sequence "
                        + "1, 0, 1, 0, 1, ... belongs to the fair coin on {-1, 1}, and 1, 0, 0, 0, ... to the point "
                        + "mass at 0; their weights are listed with the definition. No sequence that starts with "
                        + "1, 0, 2 is a moment sequence on [-1, 1], since w_m(2, 1) = 1 - 2 = -1.")),
                    Paragraph(Text(
                        "One level is not enough. A sequence that starts with 1, 0, -1 has the weights 0, 2, 0 for "
                        + "N = 2, the weights 1, 1 for N = 1 and the weight 1 for N = 0. For N = 3 the weights at "
                        + "s = 0 and s = 3 are m_3 - 2 and -2 - m_3. Their sum is -4, so one of them is negative "
                        + "whatever m_3 is, as it must be because the integral of q^2 is never "
                        + "negative. This example is also checked by hand."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-criterion-unique"),
                DeclarationHandle.Create(Prefix + "existsUnique_measure_iff_momentWeight_nonneg"),
                H("Moment sequences on [-1, 1] with the unique measure"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence,
                    Open, Unique, Represents(Finite(Mu)), Close, Esc,
                    Iff, Sp, Nonneg))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The same criterion with exactly one measure: existence is the preceding theorem, and two "
                    + "such measures have the same moments and are equal. So the finite measures carried by "
                    + "[-1, 1] correspond one to one to the real sequences with nonnegative weights."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-probability"),
                DeclarationHandle.Create(Prefix + "isProbabilityMeasure_iff_moment_zero"),
                H("Probability measures have first term one"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, ForallMeasure, HasMoments, Sp, Implies, Sp,
                    Open, MassOne, Sp, Iff, Sp, Term(D(0)), Sp, Eq, Sp, D(1), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The moment of order zero is the total mass as a real number. An infinite mass has the real "
                    + "value 0, so m_0 = 1 also excludes infinite measures, and neither finiteness nor the "
                    + "support condition is needed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hausdorff-moment-interval-probability-criterion"),
                DeclarationHandle.Create(Prefix + "existsUnique_probabilityMeasure_iff"),
                H("Moment sequences of probability measures on [-1, 1]"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence,
                    Open, Unique, Represents(MassOne), Close, Esc,
                    Iff, Sp, Term(D(0)), Sp, Eq, Sp, D(1), Sp, Land, Sp, Nonneg))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The probability measures carried by [-1, 1] correspond one to one to the real sequences "
                    + "with m_0 = 1 and nonnegative weights. The condition m_0 = 1 is not implied by the weights: "
                    + "the zero sequence has zero weights and belongs to the zero measure."))),
                DescribeRole.Theorem))));
}
