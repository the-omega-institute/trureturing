using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class ExchangeableReadingMembersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers.";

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

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula Fin(Formula n) => Seq(Op("Fin"), Sp, n);

    private static Formula Configs(Formula cells) => Seq(Fin(cells), Sp, To, Sp, Unit);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula NonnegReals { get; } = Subscript(Reals, Seq(Ge, Sp, D(0)));

    private static Formula Measures { get; } = Seq(Op("Measure"), Open, Reals, Close);

    private static Formula Exch(Formula measure, Formula cells) =>
        Subscript(Superscript(Op("exch"), Seq(Open, cells, Close)), measure);

    private static Formula Law(Formula eps) => Subscript(Mu, eps);

    private static Formula Dirac(Formula point) => Subscript(DeltaLower, point);

    private static Formula Integral(Formula integrand, Formula measure) =>
        Seq(Int, Sp, integrand, Sp, F.Id("d"), measure, Open, Q, Close);

    private static Formula Mass(Formula measure, Formula set) => Seq(measure, Open, set, Close);

    private static Formula Icc { get; } = Seq(OpenBracket, Minus, D(1), Comma, Sp, D(1), CloseBracket);

    private static Formula Ioo { get; } = Seq(Open, Minus, D(1), Comma, Sp, D(1), Close);

    private static Formula Probability(Formula measure) => Seq(Mass(measure, Reals), Sp, Eq, Sp, D(1));

    private static Formula Carried(Formula measure) =>
        Seq(Mass(measure, Seq(Reals, Sp, Setminus, Sp, Icc)), Sp, Eq, Sp, D(0));

    private static Formula Mean(Formula measure) => Seq(Integral(Q, measure), Sp, Eq, Sp, D(0));

    private static Formula ForallMeasure(Formula measure) =>
        Seq(Forall, Sp, measure, Sp, InMacro, Sp, Measures, Comma, Esc);

    private static Formula ForallCells { get; } = Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Esc);

    private static Formula ForallConfigs(Formula cells) =>
        Seq(Forall, Sp, X, Comma, Sp, Y, Colon, Configs(cells), Comma, Esc);

    private static Formula Iterated(Formula cells) =>
        Subscript(Superscript(Kappa, Seq(Open, cells, Close)), Varepsilon);

    private static Formula PositiveMass { get; } = Mass(Mu, Ioo);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a probability measure mu with mean zero carried by [-1, 1], the mixture over mu of independent-cell "
        + "readings of N >= 1 cells has least feature dimension 5^N, or 1 + 4^N when mu gives no mass to (-1, 1); it "
        + "is the tensor or the product reading exactly in the stated cases, and the two-point law gives the "
        + "iterated two-cell rule.",
        H("Feature rank and named members of the mixtures"),
        Blocks(
            Describe.Lean(DescribeId.Create("exchangeable-reading-members-two-point-law"),
                DeclarationHandle.Create(Prefix + "twoPointLaw"),
                H("Two-point law with parameter epsilon"),
                StatementSource.FromAuthor(Disp(Seq(
                    Law(Varepsilon), Sp, Eq, Sp,
                    Fraction(Varepsilon, Seq(D(1), Sp, Plus, Sp, Varepsilon)), Sp, Dirac(D(1)), Sp, Plus, Sp,
                    Fraction(D(1), Seq(D(1), Sp, Plus, Sp, Varepsilon)), Sp, Dirac(Seq(Minus, Varepsilon)),
                    Comma, Quad, Sp, Varepsilon, Sp, InMacro, Sp, NonnegReals))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Here exch^(N)_mu is the mixture over a measure mu of the independent-cell readings "
                    + "ind_q(x, y), the product over the cells of k(x_a, y_a) + q (1 - k(x_a, y_a)), both "
                    + "defined in the module on mixtures of independent-cell readings, and a measure is carried "
                    + "by a set when the complement of the set has measure zero. "
                    + "For a nonnegative real epsilon the law puts mass epsilon/(1 + epsilon) at the point 1 and "
                    + "mass 1/(1 + epsilon) at the point -epsilon. For epsilon = 0 it is the point mass at 0, "
                    + "and for epsilon = 1 it is the fair law on {-1, 1}. Its mean is "
                    + "(epsilon - epsilon)/(1 + epsilon) = 0 and its second moment is "
                    + "(epsilon + epsilon^2)/(1 + epsilon) = epsilon; these two moments are checked by hand and "
                    + "not part of the formal statement, and the mean also follows from the theorems below, as "
                    + "explained there."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchangeable-reading-members-two-point-law-probability"),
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
            Describe.Lean(DescribeId.Create("exchangeable-reading-members-integral-weight-pos"),
                DeclarationHandle.Create(Prefix + "integral_weight_pos"),
                H("Positive weights of a measure with mass in (-1, 1)"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallMeasure(Mu),
                    Mass(Mu, Reals), Sp, Lt, Sp, Infty, Sp, Implies, Sp, Carried(Mu), Sp, Implies, Sp,
                    D(0), Sp, Lt, Sp, PositiveMass, Sp, Implies, Esc,
                    Forall, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    D(0), Sp, Lt, Sp,
                    Integral(Seq(
                        Superscript(Seq(Open, Fraction(Seq(D(1), Sp, Plus, Sp, Q), D(2)), Close), F.Id("a")), Sp,
                        Superscript(Seq(Open, Fraction(Seq(D(1), Sp, Minus, Sp, Q), D(2)), Close), F.Id("b"))),
                        Mu)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let mu be a finite measure carried by [-1, 1]. The function "
                        + "((1 + q)/2)^a ((1 - q)/2)^b lies between 0 and 1 on [-1, 1], so it is integrable, and "
                        + "it is positive on (-1, 1). If mu gives positive mass to (-1, 1), its integral is "
                        + "positive. For a + b = N this integral is the weight of a set of b among N cells in "
                        + "the mixture expansion. Mean zero and mass one are not needed.")),
                    Paragraph(Text(
                        "Two hypotheses are necessary, as examples checked by hand show; they are not part of "
                        + "the formal statement. The point mass at 1 gives no mass to (-1, 1), and for a = 0 "
                        + "and b = 1 its integral is 0. The sum of the point masses at 0 and 3 is not carried by "
                        + "[-1, 1], and for a = 0 and b = 1 its integral is 1/2 - 1 = -1/2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-members-feature-rank"),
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
                        + "mu gives positive mass to (-1, 1), every weight of the mixture expansion is an "
                        + "integral of the form in the previous theorem (by the mixture expansion of the module on "
                        + "mixtures of independent-cell readings), so every weight is positive and "
                        + "the least feature dimension of a mixture, the sum of 4^|S| over the sets of positive "
                        + "weight, is (1 + 4)^N. If mu gives no mass to (-1, 1), it is carried by {-1, 1}, the "
                        + "mean condition forces the masses 1/2 and 1/2, and the reading is the tensor reading, "
                        + "whose least feature dimension is 1 + 4^N.")),
                    Paragraph(Text(
                        "The hypotheses N >= 1 and mean zero are necessary: for N = 0 the reading is the "
                        + "constant one, of least dimension 1, while the formula gives 2 for the fair law on "
                        + "{-1, 1}; the point mass at 1 is a probability measure without mass in (-1, 1) whose "
                        + "reading is the constant one, again of least dimension 1. The support hypothesis is "
                        + "necessary as well, since for N = 2 the law (delta_(-2) + delta_2)/2 gives the weight "
                        + "-3/4 to each single cell and then no feature map exists. "
                        + "Mass one is used only to identify the case without mass in "
                        + "(-1, 1); a positive multiple of a law has the same least feature dimension. These "
                        + "examples and the last remark are checked by hand and not part of the formal "
                        + "statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-members-tensor"),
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
            Describe.Lean(DescribeId.Create("exchangeable-reading-members-product"),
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
            Describe.Lean(DescribeId.Create("exchangeable-reading-members-two-point-support"),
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
            Describe.Lean(DescribeId.Create("exchangeable-reading-members-two-point-reading"),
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
                        + "for marginal readings of the module on mixtures of independent-cell readings shows that the folded rule gives a marginal reading for every "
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
