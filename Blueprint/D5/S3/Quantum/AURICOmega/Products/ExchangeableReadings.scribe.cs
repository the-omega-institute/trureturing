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

    private static Formula Measures { get; } = Seq(Op("Measure"), Open, Reals, Close);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula Single(Formula left, Formula right) => Seq(F.Id("k"), Pair(left, right));

    private static Formula CellReading { get; } = Single(Subscript(X, Cell), Subscript(Y, Cell));

    private static Formula OneMinus(Formula value) => Seq(Open, D(1), Sp, Minus, Sp, value, Close);

    private static Formula Independent(Formula q) => Subscript(Op("ind"), q);

    private static Formula Exch(Formula measure, Formula cells) =>
        Subscript(Superscript(Op("exch"), Seq(Open, cells, Close)), measure);

    private static Formula Integral(Formula integrand, Formula measure) =>
        Seq(Int, Sp, integrand, Sp, F.Id("d"), measure, Open, Q, Close);

    private static Formula Moment(Formula order, Formula measure) =>
        Integral(Superscript(Q, order), measure);

    private static Formula Mass(Formula measure, Formula set) => Seq(measure, Open, set, Close);

    private static Formula Icc { get; } = Seq(OpenBracket, Minus, D(1), Comma, Sp, D(1), CloseBracket);

    private static Formula Finite(Formula measure) =>
        Seq(Mass(measure, Reals), Sp, Lt, Sp, Infty);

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

    private static Formula SignFlip(Formula set) => Subscript(F.Id("s"), set);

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
                    + "when q^|A| is not integrable. No hypothesis on mu is needed for this formula. For a "
                    + "finite measure carried by [-1, 1] the reading is affine in each single-cell reading "
                    + "separately, so it is determined by its values on the 2^N corners where every cell "
                    + "reads 0 or 1, and these corner values are exactly the moments; the next three "
                    + "theorems use this."))),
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
                        "The readings of all numbers of cells together determine a finite measure mu carried by "
                        + "[-1, 1], because its moments do. This is not proved in this module. In the module "
                        + "D5/S3/Analysis/HausdorffMomentInterval the uniqueness is measure_eq_of_moments_eq, and "
                        + "for probability measures it is part of existsUnique_probabilityMeasure_iff."))),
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
                        "Conversely, every family of marginal readings, one for each number of cells, that is "
                        + "consistent under dropping a cell that reads one arises in this way from a probability "
                        + "measure on [-1, 1] with mean zero, and no other measure on the real line gives the same "
                        + "readings. This is not proved in this module; it is "
                        + "isConsistentFamily_iff_exists_measure in the module "
                        + "D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies."))),
                DescribeRole.Theorem))));
}
