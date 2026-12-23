using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class ExchangeableReadingsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Unit { get; } = Seq(Op("unitary"), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula Q { get; } = F.Id("q");

    private static Formula M { get; } = F.Id("m");

    private static Formula S { get; } = F.Id("S");

    private static Formula A { get; } = F.Id("A");

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula Fin(Formula n) => Seq(Op("Fin"), Sp, n);

    private static Formula Configs(Formula cells) => Seq(Fin(cells), Sp, To, Sp, Unit);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula NonnegReals { get; } = Subscript(Reals, Seq(Ge, Sp, D(0)));

    private static Formula Measures { get; } = Seq(Op("Measure"), Open, Reals, Close);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula Single(Formula left, Formula right) => Seq(F.Id("k"), Pair(left, right));

    private static Formula CellReading { get; } = Single(Subscript(X, Cell), Subscript(Y, Cell));

    private static Formula OneMinus(Formula value) => Seq(Open, D(1), Sp, Minus, Sp, value, Close);

    private static Formula Independent(Formula q) => Subscript(Op("ind"), q);

    private static Formula Exch(Formula measure, Formula cells) =>
        Subscript(Superscript(Op("exch"), Seq(Open, cells, Close)), measure);

    private static Formula Law(Formula eps) => Subscript(Mu, eps);

    private static Formula Dirac(Formula point) => Subscript(DeltaLower, point);

    private static Formula Integral(Formula integrand, Formula measure) =>
        Seq(Int, Sp, integrand, Sp, F.Id("d"), measure, Open, Q, Close);

    private static Formula Moment(Formula order, Formula measure) =>
        Integral(Superscript(Q, order), measure);

    private static Formula Mass(Formula measure, Formula set) => Seq(measure, Open, set, Close);

    private static Formula Icc { get; } = Seq(OpenBracket, Minus, D(1), Comma, Sp, D(1), CloseBracket);

    private static Formula Ioo { get; } = Seq(Open, Minus, D(1), Comma, Sp, D(1), Close);

    private static Formula Finite(Formula measure) =>
        Seq(Mass(measure, Reals), Sp, Lt, Sp, Infty);

    private static Formula Probability(Formula measure) => Seq(Mass(measure, Reals), Sp, Eq, Sp, D(1));

    private static Formula Carried(Formula measure) =>
        Seq(Mass(measure, Seq(Reals, Sp, Setminus, Sp, Icc)), Sp, Eq, Sp, D(0));

    private static Formula Mean(Formula measure) => Seq(Integral(Q, measure), Sp, Eq, Sp, D(0));

    private static Formula ForallMeasure(Formula measure) =>
        Seq(Forall, Sp, measure, Sp, InMacro, Sp, Measures, Comma, Esc);

    private static Formula ForallCells { get; } = Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Esc);

    private static Formula ForallConfigs(Formula cells) =>
        Seq(Forall, Sp, X, Comma, Sp, Y, Colon, Configs(cells), Comma, Esc);

    private static Formula Weight(Formula set) =>
        Seq(Superscript(Seq(Open, Fraction(Seq(D(1), Sp, Plus, Sp, Q), D(2)), Close), Seq(N, Sp, Minus, Sp, Card(set))),
            Sp, Superscript(Seq(Open, Fraction(Seq(D(1), Sp, Minus, Sp, Q), D(2)), Close), Card(set)));

    private static Formula Marginal(Formula kappa) => Seq(Op("IsMarginalReading"), Open, kappa, Close);

    private static Formula Iterated(Formula cells) =>
        Subscript(Superscript(Kappa, Seq(Open, cells, Close)), Varepsilon);

    private static Formula SignFlip(Formula set) => Subscript(F.Id("s"), set);

    private static Formula PositiveMass { get; } = Mass(Mu, Ioo);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Averaging over a measure mu on the parameter q the readings of N unit-quaternion cells that read "
        + "k + q (1 - k) independently gives a reading whose flip values are the moments of mu; for mu carried "
        + "by [-1, 1] it is a marginal reading exactly when N = 0 or mu is a probability measure with mean zero.",
        H("Mixtures of independent-cell readings"),
        Blocks(
            Describe.Lean(DescribeId.Create("exchangeable-readings-independent"),
                DeclarationHandle.Create(Prefix + "independentReading"),
                H("Independent-cell reading with parameter q"),
                StatementSource.FromAuthor(Disp(Seq(
                    Independent(Q), Pair(X, Y), Sp, Eq, Sp,
                    Subscript(Prod, Seq(Cell, Sp, InMacro, Sp, Fin(N))), Sp,
                    Open, CellReading, Sp, Plus, Sp, Q, Sp, OneMinus(CellReading), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Here k(x_a, y_a) = (1 + inner(x_a, y_a))/2 is the single-cell reading of cell a, and q is a "
                    + "real number. Each cell is read on its own by k + q (1 - k) and the cells are multiplied, "
                    + "as for independent cells. For q = 0 this is the product reading, for q = 1 it is the "
                    + "constant one, and for q = -1 each factor is 2k - 1 = inner(x_a, y_a). Writing "
                    + "k + q (1 - k) = (1 + q)/2 + (1 - q)/2 inner(x_a, y_a) and expanding the product, the reading "
                    + "is the mixture of products of cell overlaps whose weight on a set S of cells is "
                    + "((1 + q)/2)^(N - |S|) ((1 - q)/2)^|S|: for -1 <= q <= 1 each cell independently keeps "
                    + "its overlap with probability (1 - q)/2. This expansion is used in the proofs below; as a "
                    + "separate identity it is checked by hand and not part of the formal statement."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchangeable-readings-reading"),
                DeclarationHandle.Create(Prefix + "exchangeableReading"),
                H("Mixture over a measure on the parameter"),
                StatementSource.FromAuthor(Disp(Seq(
                    Exch(Mu, N), Pair(X, Y), Sp, Eq, Sp, Integral(Seq(Independent(Q), Pair(X, Y)), Mu)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a measure mu on the real line and configurations x and y of N cells, the reading "
                    + "exch^(N)_mu(x, y) is the Bochner integral of the independent-cell reading over the "
                    + "parameter q. In words: pick one number q from mu, let every cell independently read "
                    + "k + q (1 - k), and average over q. The same q is shared by all cells, so for a measure "
                    + "that is not a point mass the cells are correlated through q. The integral follows the "
                    + "Bochner convention: a function that is not integrable has integral zero. For a finite "
                    + "measure carried by [-1, 1] the integrand is a polynomial in q of degree at most N and "
                    + "is integrable. In the displays below, a measure is carried by a set when the "
                    + "complement of the set has measure zero, which is how Lean's almost-every statements "
                    + "such as: almost every q lies in [-1, 1], are written out."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchangeable-readings-two-point-law"),
                DeclarationHandle.Create(Prefix + "twoPointLaw"),
                H("Two-point law with parameter epsilon"),
                StatementSource.FromAuthor(Disp(Seq(
                    Law(Varepsilon), Sp, Eq, Sp,
                    Fraction(Varepsilon, Seq(D(1), Sp, Plus, Sp, Varepsilon)), Sp, Dirac(D(1)), Sp, Plus, Sp,
                    Fraction(D(1), Seq(D(1), Sp, Plus, Sp, Varepsilon)), Sp, Dirac(Seq(Minus, Varepsilon)),
                    Comma, Quad, Sp, Varepsilon, Sp, InMacro, Sp, NonnegReals))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a nonnegative real epsilon the law puts mass epsilon/(1 + epsilon) at the point 1 and "
                    + "mass 1/(1 + epsilon) at the point -epsilon. For epsilon = 0 it is the point mass at 0, "
                    + "and for epsilon = 1 it is the fair law on {-1, 1}. Its mean is "
                    + "(epsilon - epsilon)/(1 + epsilon) = 0 and its second moment is "
                    + "(epsilon + epsilon^2)/(1 + epsilon) = epsilon; these two moments are checked by hand and "
                    + "not part of the formal statement, and the mean also follows from the theorems below, as "
                    + "explained there."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchangeable-readings-two-point-law-probability"),
                DeclarationHandle.Create(Prefix + "isProbabilityMeasure_twoPointLaw"),
                H("The two-point law is a probability measure"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Varepsilon, Sp, InMacro, Sp, NonnegReals, Comma, Esc,
                    Probability(Law(Varepsilon))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The two masses epsilon/(1 + epsilon) and 1/(1 + epsilon) add up to one. The statement is "
                    + "an instance, so the probability-measure hypotheses of the theorems below are found "
                    + "automatically for the two-point law."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-order"),
                DeclarationHandle.Create(Prefix + "exchangeableReading_comp_perm"),
                H("The order of the cells does not matter"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallCells, ForallMeasure(Mu),
                    Forall, Sp, SigmaLower, Sp, InMacro, Sp, Seq(Op("Perm"), Open, Fin(N), Close), Comma, Esc,
                    ForallConfigs(N),
                    Exch(Mu, N), Pair(Seq(X, Sp, Circ, Sp, SigmaLower), Seq(Y, Sp, Circ, Sp, SigmaLower)), Sp, Eq, Sp,
                    Exch(Mu, N), Pair(X, Y)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every measure, renumbering the cells by a permutation sigma does not change the "
                    + "reading. For each q the independent-cell reading is a product over the cells, and a "
                    + "product does not depend on the order of its factors; the integral over q keeps this. "
                    + "No hypothesis on mu is needed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-drop-cell"),
                DeclarationHandle.Create(Prefix + "exchangeableReading_succ_of_eq"),
                H("Dropping a cell that reads one"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallCells, ForallMeasure(Mu),
                    Forall, Sp, Cell, Sp, InMacro, Sp, Fin(Seq(Open, N, Sp, Plus, Sp, D(1), Close)), Comma, Esc,
                    ForallConfigs(Seq(Open, N, Sp, Plus, Sp, D(1), Close)),
                    Subscript(X, Cell), Sp, Eq, Sp, Subscript(Y, Cell), Sp, Implies, Sp,
                    Exch(Mu, Seq(N, Sp, Plus, Sp, D(1))), Pair(X, Y), Sp, Eq, Sp,
                    Exch(Mu, N), Pair(Seq(X, Sp, Circ, Sp, Subscript(Op("succAbove"), Cell)),
                        Seq(Y, Sp, Circ, Sp, Subscript(Op("succAbove"), Cell)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If the two configurations of N + 1 cells agree in cell a, the reading is the reading of "
                    + "the other N cells, which succAbove_a lists in their order. The cell a reads "
                    + "k(x_a, x_a) = 1, and its factor in the independent-cell reading is "
                    + "1 + q (1 - 1) = 1 for every q, so it drops out before the integral is taken. Together "
                    + "with the order invariance this says that the readings exch^(N)_mu for N = 0, 1, 2, ... "
                    + "form one consistent family: a cell that reads one can be removed anywhere. No "
                    + "hypothesis on mu is needed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-flip-moment"),
                DeclarationHandle.Create(Prefix + "exchangeableReading_one_signFlip"),
                H("Flip values are the moments"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallCells, ForallMeasure(Mu),
                    Forall, Sp, A, Sp, Subseteq, Sp, Fin(N), Comma, Esc,
                    Exch(Mu, N), Pair(D(1), SignFlip(A)), Sp, Eq, Sp, Moment(Card(A), Mu)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The flip configuration s_A is -1 on the cells of A and 1 elsewhere. Against the "
                    + "configuration of ones a cell of A reads k(1, -1) = 0 and contributes the factor q, and "
                    + "every other cell reads one and contributes the factor 1. So the independent-cell reading "
                    + "is q^|A| and the reading is the moment of order |A| of mu, with the Bochner convention "
                    + "when q^|A| is not integrable. No hypothesis on mu is needed. Since the reading is affine "
                    + "in each single-cell reading separately, it is determined by its values on the 2^N "
                    + "corners where every cell reads 0 or 1, and these corner values are exactly the "
                    + "moments; this is the content of the next three theorems."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-mixture"),
                DeclarationHandle.Create(Prefix + "exchangeableReading_eq_mixture"),
                H("Mixture expansion"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallCells, ForallMeasure(Mu),
                    Finite(Mu), Sp, Implies, Sp, Carried(Mu), Sp, Implies, Esc,
                    Exch(Mu, N), Sp, Eq, Sp,
                    Subscript(Op("mixture"), Seq(Open, S, Sp, Mapsto, Sp, Integral(Weight(S), Mu), Close))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite measure carried by [-1, 1] the reading is the mixture of products of cell "
                    + "overlaps whose weight on a set S of cells is the average over mu of the weight "
                    + "((1 + q)/2)^(N - |S|) ((1 - q)/2)^|S| of the independent-cell reading. The two "
                    + "hypotheses only make each weight integrable, so that the integral of the finite sum is "
                    + "the sum of the integrals. They cannot simply be dropped: for the measure with infinite "
                    + "mass at 0 plus a unit mass at 1 and one cell with k = 0, the reading is the integral of "
                    + "q, which is 1, while every weight is a non-integrable function and the mixture is 0; "
                    + "this example is checked by hand and not part of the formal statement. The weights are "
                    + "nonnegative because (1 + q)/2 and (1 - q)/2 are nonnegative on [-1, 1]."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-moments"),
                DeclarationHandle.Create(Prefix + "exchangeableReading_eq_iff"),
                H("The reading of N cells knows exactly the moments up to order N"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallCells, Forall, Sp, Mu, Comma, Sp, Nu, Sp, InMacro, Sp, Measures, Comma, Esc,
                    Finite(Mu), Sp, Implies, Sp, Finite(Nu), Sp, Implies, Sp,
                    Carried(Mu), Sp, Implies, Sp, Carried(Nu), Sp, Implies, Esc,
                    Open, Exch(Mu, N), Sp, Eq, Sp, Exch(Nu, N), Sp, Iff, Sp,
                    Forall, Sp, M, Sp, Le, Sp, N, Comma, Sp, Moment(M, Mu), Sp, Eq, Sp, Moment(M, Nu), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Two finite measures carried by [-1, 1] give the same reading of N cells exactly when "
                        + "their moments of order 0 to N agree. If the readings agree, so do their flip values, "
                        + "and the flip value at a set of m cells is the m-th moment. Conversely the reading is "
                        + "the combination of its flip values with the products of k(x_a, y_a) and "
                        + "1 - k(x_a, y_a) as coefficients, one product for each set of flipped cells; this "
                        + "follows from the mixture expansion and the flip expansion of a mixture. So the "
                        + "moments up to order N determine the reading.")),
                    Paragraph(Text(
                        "Consequences, checked by hand and not part of the formal statement. The fair law "
                        + "on {-1, 1} and the law with mass 1/4 at -1, 1/2 at 0 and 1/4 at 1 have the same "
                        + "moments of order 0 and 1 but second moments 1 and 1/2, so their readings agree for "
                        + "one cell and differ for two. The hypotheses only provide integrability: for the "
                        + "Cauchy law and the point mass at 0 the Bochner moments of order 0 and 1 are 1 and 0 "
                        + "for both, but for one cell with k = 1/2 the Cauchy reading is the integral of a "
                        + "non-integrable function, 0, while the point mass gives 1/2.")),
                    Paragraph(Text(
                        "Not proved here: that mu itself is determined by the readings of all numbers of "
                        + "cells. A measure carried by [-1, 1] is determined by all its moments (the Hausdorff "
                        + "moment problem is determinate), so the readings of all N together determine mu; "
                        + "this classical fact is not formalized in this module."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-nonneg"),
                DeclarationHandle.Create(Prefix + "exchangeableReading_nonneg_iff"),
                H("Nonnegative readings"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallCells, ForallMeasure(Mu),
                    Finite(Mu), Sp, Implies, Sp, Carried(Mu), Sp, Implies, Esc,
                    Open, Open, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, D(0), Sp, Le, Sp, Exch(Mu, N), Pair(X, Y),
                    Close, Sp, Iff, Sp,
                    Forall, Sp, M, Sp, Le, Sp, N, Comma, Sp, D(0), Sp, Le, Sp, Moment(M, Mu), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite measure carried by [-1, 1] the reading of N cells is nonnegative on all "
                    + "pairs of configurations exactly when the moments of order 0 to N are nonnegative. The "
                    + "flip values are the moments, which gives one direction. For the other, the reading is "
                    + "the combination of the moments with products of the numbers k(x_a, y_a) and "
                    + "1 - k(x_a, y_a), which lie in [0, 1]. For example the point mass at -1 has first "
                    + "moment -1, and its reading of one cell is 2k - 1 = inner(x, y), which is negative at "
                    + "x = 1 and y = -1. The hypotheses are used only for integrability."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-marginal"),
                DeclarationHandle.Create(Prefix + "isMarginalReading_exchangeableReading_iff"),
                H("When the mixture is a marginal reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallCells, ForallMeasure(Mu),
                    Carried(Mu), Sp, Implies, Esc,
                    Open, Marginal(Exch(Mu, N)), Sp, Iff, Sp,
                    N, Sp, Eq, Sp, D(0), Sp, Lor, Sp,
                    Open, Seq(Op("toReal"), Open, Mass(Mu, Reals), Close), Sp, Eq, Sp, D(1), Sp, Land, Sp,
                    Mean(Mu), Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a measure carried by [-1, 1] the reading of N cells is a marginal reading exactly "
                        + "when N = 0, or mu has total mass one and mean zero; toReal(mu(R)) = 1 is the same as "
                        + "mu(R) = 1, since an infinite mass has real value 0. No finiteness hypothesis is "
                        + "needed. The reading is invariant under translation for every mu, because every "
                        + "single-cell reading is. At two equal configurations the reading is mu(R) as a real "
                        + "number, so the base-point condition forces mass one, and then mu is finite. At the "
                        + "configuration of ones against a configuration that differs from it in one cell, "
                        + "where that cell reads k, the reading of a finite mu is mu(R) k + (mean of mu) (1 - k); "
                        + "this equals k for every k exactly when the mass is one and the mean is zero. When "
                        + "the mass is one, the measure is finite, the mixture "
                        + "expansion applies, the weights are nonnegative on [-1, 1], and nonnegative weights "
                        + "give nonnegative Gram forms. For N = 0 the reading is the constant mu(R) as a real "
                        + "number, which has nonnegative Gram forms, and the other two conditions are empty.")),
                    Paragraph(Text(
                        "The support hypothesis is necessary. The law (delta_(-2) + delta_2)/2 has mass one "
                        + "and mean zero, so the base-point condition holds, but for two cells its weights are "
                        + "5/4 on the empty set and on the set of both cells and (1 - 4)/4 = -3/4 on each "
                        + "single cell. On the four flip configurations the Gram form with the signs "
                        + "(-1)^|{0} meet A| equals 16 times -3/4, that is -12, so the reading is not a "
                        + "marginal reading. This example is checked by hand with exact arithmetic and not part "
                        + "of the formal statement.")),
                    Paragraph(Text(
                        "Not proved here: that every family of marginal readings, one for each number of "
                        + "cells, that is invariant under permutations of the cells and consistent under "
                        + "dropping a cell that reads one arises in this way from a probability measure on "
                        + "[-1, 1] with mean zero. Such a representation would follow the pattern of de "
                        + "Finetti's theorem on exchangeable sequences; it is not formalized here, and its "
                        + "transfer to these readings is not checked."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-feature-rank"),
                DeclarationHandle.Create(Prefix + "exchangeableReading_least_feature_rank"),
                H("Least feature dimension"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallCells, ForallMeasure(Mu),
                    Probability(Mu), Sp, Implies, Sp, Carried(Mu), Sp, Implies, Sp, Mean(Mu), Sp, Implies, Sp,
                    D(1), Sp, Le, Sp, N, Sp, Implies, Esc,
                    Op("IsLeast"), Sp,
                    OpenBrace, F.Id("r"), Sp, InMacro, Sp, Naturals, Sp, Mid, Sp,
                    Exists, Sp, Varphi, Colon, Open, Configs(N), Close, Sp, To, Sp, Superscript(Reals, F.Id("r")),
                    Comma, Esc,
                    ForallConfigs(N),
                    Exch(Mu, N), Pair(X, Y), Sp, Eq, Sp,
                    Seq(Langle, Sp, Varphi, Open, X, Close, Comma, Sp, Varphi, Open, Y, Close, Sp, Rangle),
                    CloseBrace, Esc,
                    Op("ite"), Open, PositiveMass, Sp, Eq, Sp, D(0), Comma, Sp,
                    D(1), Sp, Plus, Sp, Superscript(D(4), N), Comma, Sp, Superscript(D(5), N), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a probability measure with mean zero carried by [-1, 1] and at least one cell, "
                        + "the least dimension of a real Euclidean space carrying a feature map of the reading "
                        + "is 1 + 4^N if mu gives no mass to the open interval (-1, 1), and 5^N otherwise. If "
                        + "mu gives positive mass to (-1, 1), every weight of the mixture expansion is the "
                        + "integral of a function that is positive on (-1, 1), so every weight is positive and "
                        + "the least feature dimension of a mixture, the sum of 4^|S| over the sets of positive "
                        + "weight, is (1 + 4)^N. If mu gives no mass to (-1, 1), it is carried by {-1, 1}, the "
                        + "mean condition forces the masses 1/2 and 1/2, and the reading is the tensor reading, "
                        + "whose least feature dimension is 1 + 4^N.")),
                    Paragraph(Text(
                        "The hypotheses N >= 1 and mean zero are necessary: for N = 0 the reading is the "
                        + "constant one, of least dimension 1, while the formula gives 2 for the fair law on "
                        + "{-1, 1}; the point mass at 1 is a probability measure without mass in (-1, 1) whose "
                        + "reading is the constant one, again of least dimension 1. The support hypothesis is "
                        + "necessary as well, since (delta_(-2) + delta_2)/2 has a negative weight and then no "
                        + "feature map exists. Mass one is used only to identify the case without mass in "
                        + "(-1, 1); a positive multiple of a law has the same least feature dimension. These "
                        + "examples and the last remark are checked by hand and not part of the formal "
                        + "statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-tensor"),
                DeclarationHandle.Create(Prefix + "exchangeableReading_eq_tensorReading_iff"),
                H("When the mixture is the tensor reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallCells, ForallMeasure(Mu),
                    Probability(Mu), Sp, Implies, Sp, Carried(Mu), Sp, Implies, Sp, Mean(Mu), Sp, Implies, Esc,
                    Open, Exch(Mu, N), Sp, Eq, Sp, Subscript(Op("tensorReading"), N), Sp, Iff, Sp,
                    N, Sp, Le, Sp, D(1), Sp, Lor, Sp, PositiveMass, Sp, Eq, Sp, D(0), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The tensor reading (1 + product of the overlaps inner(x_a, y_a))/2 is the reading of "
                    + "the fair law on {-1, 1}, half mass at -1 and half mass at 1. For a probability measure "
                    + "with mean zero carried by [-1, 1], the reading of N cells is the tensor reading exactly "
                    + "when N <= 1 or mu gives no mass to (-1, 1). For N <= 1 every such mu gives the product "
                    + "of the single-cell readings, which for at most one cell is also the tensor reading. For "
                    + "N >= 2 a measure with mass in (-1, 1) has least feature dimension 5^N, larger than the "
                    + "1 + 4^N of the tensor reading. Without the support hypothesis the criterion fails: "
                    + "(delta_(-2) + delta_2)/2 gives no mass to (-1, 1) but has weight -3/4 on single cells "
                    + "for N = 2, while the tensor reading has weight zero there; this is checked by hand and "
                    + "not part of the formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-product"),
                DeclarationHandle.Create(Prefix + "exchangeableReading_eq_productReading_iff"),
                H("When the mixture is the product reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallCells, ForallMeasure(Mu),
                    Probability(Mu), Sp, Implies, Sp, Carried(Mu), Sp, Implies, Sp, Mean(Mu), Sp, Implies, Esc,
                    Open, Exch(Mu, N), Sp, Eq, Sp, Subscript(Op("productReading"), N), Sp, Iff, Sp,
                    N, Sp, Le, Sp, D(1), Sp, Lor, Sp,
                    Mass(Mu, Seq(Reals, Sp, Setminus, Sp, OpenBrace, D(0), CloseBrace)), Sp, Eq, Sp, D(0), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The product reading, the product of the single-cell readings, is the reading of the point "
                    + "mass at 0. For a probability measure with mean zero carried by [-1, 1], the reading of "
                    + "N cells is the product reading exactly when N <= 1 or mu is carried by 0, written in "
                    + "Lean as: almost every q is 0. For N >= 2 the flip value at two cells is the second "
                    + "moment of mu, while the product reading is zero there, and a second moment zero forces "
                    + "q = 0 almost everywhere. For N <= 1 total mass one and mean zero already give the "
                    + "product reading; without them it fails, for instance the point mass at 1 reads the "
                    + "constant one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-two-point-support"),
                DeclarationHandle.Create(Prefix + "ae_mem_Icc_twoPointLaw_iff"),
                H("The two-point law is carried by [-1, 1] exactly when epsilon <= 1"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Varepsilon, Sp, InMacro, Sp, NonnegReals, Comma, Esc,
                    Carried(Law(Varepsilon)), Sp, Iff, Sp, Varepsilon, Sp, Le, Sp, D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The point 1 always lies in [-1, 1], and the point -epsilon, which carries the positive "
                    + "mass 1/(1 + epsilon), lies in [-1, 1] exactly when epsilon <= 1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-readings-two-point-reading"),
                DeclarationHandle.Create(Prefix + "exchangeableReading_twoPointLaw"),
                H("The iterated two-cell rule is the reading of the two-point law"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Varepsilon, Sp, InMacro, Sp, NonnegReals, Comma, Esc,
                    ForallCells,
                    Exch(Law(Varepsilon), N), Sp, Eq, Sp, Iterated(N)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here kappa^(N)_epsilon is the two-cell rule F_epsilon(a, b) = a b + "
                        + "epsilon (1 - a)(1 - b) folded over the single-cell readings of the N cells. For "
                        + "epsilon >= 0 it is the reading of the two-point law mu_epsilon. The law integrates "
                        + "the independent-cell reading to (epsilon ind_1 + ind_(-epsilon))/(1 + epsilon); "
                        + "ind_1 is the constant one, and ind_(-epsilon) is the product of "
                        + "k_a - epsilon (1 - k_a), which is the closed form (epsilon + that product)/(1 + "
                        + "epsilon) of the folded rule.")),
                    Paragraph(Text(
                        "How this connects to the criterion for marginal readings, checked by hand and not "
                        + "part of the formal statement: the two-point law is a probability measure, it is "
                        + "carried by [-1, 1] exactly when epsilon <= 1, and its mean is the flip value of one "
                        + "cell, which by this theorem is k(1, -1) = 0. So for 0 <= epsilon <= 1 the criterion "
                        + "for marginal readings shows that the folded rule gives a marginal reading for every "
                        + "number of cells; this is the backward direction of the classification of the folded "
                        + "rule in the module on repeated use of the two-cell rule, obtained here from a "
                        + "different argument. For epsilon > 1 the law is not carried by [-1, 1] and this "
                        + "route says nothing; the folded rule is then not a marginal reading for two cells.")),
                    Paragraph(Text(
                        "The three named members of the family: the point mass at 0 gives the product reading, "
                        + "the fair law on {-1, 1} gives the tensor reading, and the two-point law mu_epsilon "
                        + "gives the folded two-cell rule; mu_0 is the point mass at 0 and mu_1 is the fair law, "
                        + "matching the folded rule at epsilon = 0 and epsilon = 1. For N <= 1 all three "
                        + "readings coincide."))),
                DescribeRole.Theorem))));
}
