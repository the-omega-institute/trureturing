using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class ExchangeableReadingFamiliesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies.";

    private static readonly LibraryNoteRef MomentTheorem =
        LibraryNoteRef.Create("D5/L/Analysis/hausdorff1923momentprobleme");

    private static readonly LibraryNoteRef SymmetricMeasures =
        LibraryNoteRef.Create("D5/L/Analysis/hewittsavage1955symmetric");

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

    private static Formula NPlusOne { get; } = Seq(N, Sp, Plus, Sp, D(1));

    private static Formula Q { get; } = F.Id("q");

    private static Formula K { get; } = F.Id("k");

    private static Formula M { get; } = F.Id("m");

    private static Formula Size { get; } = F.Id("s");

    private static Formula S { get; } = F.Id("S");

    private static Formula A { get; } = F.Id("A");

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula Family { get; } = F.Id("f");

    private static Formula Fin(Formula n) => Seq(Op("Fin"), Sp, n);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Measures { get; } = Seq(Op("Measure"), Open, Reals, Close);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula Term(Formula order) => Subscript(M, order);

    private static Formula Member(Formula cells) => Subscript(Family, cells);

    private static Formula Weight(Formula level, Formula index) => Seq(Subscript(F.Id("p"), M), Pair(level, index));

    private static Formula Mixture(Formula level) =>
        Subscript(Op("mixture"), Seq(Open, S, Sp, Mapsto, Sp, Weight(level, Card(S)), Close));

    private static Formula FlipValue(Formula order) => Seq(Op("flipValue"), Pair(Family, order));

    private static Formula SignFlip(Formula set) => Subscript(F.Id("s"), set);

    private static Formula Exch(Formula measure) =>
        Subscript(Superscript(Op("exch"), Seq(Open, N, Close)), measure);

    private static Formula Integral(Formula integrand, Formula measure) =>
        Seq(Int, Sp, integrand, Sp, F.Id("d"), measure, Open, Q, Close);

    private static Formula Moment { get; } = Integral(Superscript(Q, K), Mu);

    private static Formula Mass(Formula measure, Formula set) => Seq(measure, Open, set, Close);

    private static Formula Finite { get; } = Seq(Mass(Mu, Reals), Sp, Lt, Sp, Infty);

    private static Formula MassOne { get; } = Seq(Mass(Mu, Reals), Sp, Eq, Sp, D(1));

    private static Formula MeanZero { get; } = Seq(Integral(Q, Mu), Sp, Eq, Sp, D(0));

    private static Formula Carried(Formula measure) =>
        Seq(Mass(measure, Seq(Reals, Sp, Setminus, Sp, OpenBracket, Minus, D(1), Comma, Sp, D(1), CloseBracket)),
            Sp, Eq, Sp, D(0));

    private static Formula ForallCells => Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula ForallOrder => Seq(Forall, Sp, K, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula ForallSequence => Seq(Forall, Sp, M, Colon, Naturals, Sp, To, Sp, Reals, Comma, Esc);

    private static Formula ForallMeasure => Seq(Forall, Sp, Mu, Sp, InMacro, Sp, Measures, Comma, Esc);

    private static Formula ForallSet => Seq(Forall, Sp, A, Sp, Subseteq, Sp, Fin(N), Comma, Esc);

    private static Formula Consistent(Formula family) => Seq(Op("IsConsistentFamily"), Open, family, Close);

    private static Formula Fair(Formula sequence) => Seq(Op("IsFairMomentSequence"), Open, sequence, Close);

    private static Formula MixtureFamily { get; } = Seq(N, Sp, Mapsto, Sp, Mixture(N));

    private static Formula MomentsAreTerms { get; } =
        Seq(Open, ForallOrder, Moment, Sp, Eq, Sp, Term(K), Close);

    private static Formula MemberIsMixture { get; } =
        Seq(Open, ForallCells, Member(N), Sp, Eq, Sp, Mixture(N), Close);

    private static Formula MembersAreReadings(Formula measure) =>
        Seq(Open, ForallCells, Member(N), Sp, Eq, Sp, Exch(measure), Close);

    private static Formula OnlyMeasure { get; } =
        Seq(Exists, Sp, Mu, Sp, InMacro, Sp, Measures, Comma, Sp,
            MassOne, Sp, Land, Sp, Carried(Mu), Sp, Land, Sp, MeanZero, Sp, Land, Esc,
            Forall, Sp, Nu, Sp, InMacro, Sp, Measures, Comma, Sp,
            Open, MembersAreReadings(Nu), Sp, Iff, Sp, Nu, Sp, Eq, Sp, Mu, Close);

    private static Formula Restrict(Formula configuration) =>
        Seq(configuration, Sp, Circ, Sp, Subscript(Op("succAbove"), Cell));

    private static Formula Restriction(Formula larger, Formula smaller) =>
        Seq(ForallCells, Forall, Sp, Cell, Sp, InMacro, Sp, Fin(Seq(Open, NPlusOne, Close)), Comma, Esc,
            Forall, Sp, X, Comma, Sp, Y, Colon, Fin(Seq(Open, NPlusOne, Close)), Sp, To, Sp, Unit, Comma, Esc,
            Subscript(X, Cell), Sp, Eq, Sp, Subscript(Y, Cell), Sp, Implies, Sp,
            larger, Pair(X, Y), Sp, Eq, Sp, smaller, Pair(Restrict(X), Restrict(Y)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Families with one marginal reading for every number of unit-quaternion cells, in which a cell that is "
        + "held equal can be removed, are exactly the averages of the independent-cell readings k + q (1 - k) over "
        + "a probability measure on [-1, 1] with mean zero, and no other measure on the real line gives the same "
        + "readings.",
        H("Consistent families of marginal readings"),
        Blocks(
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-consistent"),
                DeclarationHandle.Create(Prefix + "IsConsistentFamily"),
                H("Consistent family"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(Family), Sp, Iff, Sp,
                    Open, ForallCells, Op("IsMarginalReading"), Open, Member(N), Close, Close, Sp, Land, Esc,
                    Open, Restriction(Member(NPlusOne), Member(N)), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A family f has one real function f_N of two configurations of N unit-quaternion cells "
                        + "for every N = 0, 1, 2, ... It is consistent when every f_N is a marginal reading and "
                        + "when, for two configurations of N + 1 cells that agree in some cell a, the value of "
                        + "f_(N+1) is the value of f_N at the other N cells, which succAbove_a lists in their "
                        + "order. The number of cells is arbitrary and the cell a may stand in any position. "
                        + "Independence of the order of the cells is not part of the definition; it is proved "
                        + "below.")),
                    Paragraph(Text(
                        "Any position is needed. With k_a the reading and o_a the overlap of cell a, take "
                        + "f_0 = 1, f_1 = k_0 and f_N = (1 + o_0 o_1)/2 times the product of k_a over a >= 2 for "
                        + "N >= 2. These are marginal readings, and a last cell that is held equal can be "
                        + "removed. But f_3 is 1 when cells 0 and 1 are flipped and 0 when cells 0 and 2 "
                        + "are flipped, so it depends on the order of the cells. This example is checked by "
                        + "hand and not part of the formal statement."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-flip-value"),
                DeclarationHandle.Create(Prefix + "flipValue"),
                H("Flip values of a family"),
                StatementSource.FromAuthor(Disp(Seq(
                    FlipValue(K), Sp, Eq, Sp, Member(K), Pair(D(1), SignFlip(Fin(K)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The flip value of order k is the value of f_k at the configuration of ones and the "
                    + "configuration with -1 in all k cells. It is one real number for every k, and the "
                    + "theorems below recover the whole family from this sequence."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-weight"),
                DeclarationHandle.Create(Prefix + "momentWeight"),
                H("Weights of a sequence on sets of cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Weight(N, Size), Sp, Eq, Sp, Superscript(Seq(Open, Fraction(D(1), D(2)), Close), N), Sp,
                    Subscript(F.Id("w"), M), Pair(N, Size)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Here w_m(N, s) is the weight from the Hausdorff moment theorem on [-1, 1]: the expansion of "
                    + "(1 + q)^(N-s) (1 - q)^s with m_k in place of q^k. So p_m(N, s) is the expansion of "
                    + "((1 + q)/2)^(N-s) ((1 - q)/2)^s with m_k in place of q^k, and it serves as the "
                    + "weight of one set of s among N cells. For N = 2 the empty set has weight "
                    + "(m_0 + 2 m_1 + m_2)/4, each single cell (m_0 - m_2)/4 and the set of both cells "
                    + "(m_0 - 2 m_1 + m_2)/4."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-fair-sequence"),
                DeclarationHandle.Create(Prefix + "IsFairMomentSequence"),
                H("Fair moment sequence"),
                StatementSource.FromAuthor(Disp(Seq(
                    Fair(M), Sp, Iff, Sp,
                    Term(D(0)), Sp, Eq, Sp, D(1), Sp, Land, Sp, Term(D(1)), Sp, Eq, Sp, D(0), Sp, Land, Esc,
                    Forall, Sp, N, Comma, Sp, Size, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Size, Sp, Le, Sp, N, Sp, Implies, Sp, D(0), Sp, Le, Sp, Weight(N, Size)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A real sequence is a fair moment sequence when it starts with 1, 0 and gives a nonnegative "
                    + "weight to every set of cells. None of the conditions follows from the others, as three "
                    + "sequences checked by hand show: 0, 0, 0, ... fails only the first, 1, 1, 1, ... only the "
                    + "second, and 1, 0, 2, 0, 0, ... only the third, with p_m(2, 1) = -1/4."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-flip"),
                DeclarationHandle.Create(Prefix + "flip_eq_flipValue"),
                H("Flipped cells are only counted"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Restriction(Member(NPlusOne), Member(N)), Close, Sp, Implies, Esc,
                    ForallCells, ForallSet,
                    Member(N), Pair(D(1), SignFlip(A)), Sp, Eq, Sp, FlipValue(Card(A))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If a cell that is held equal can be removed in any position, the value of f_N at the "
                    + "configuration of ones and the flip configuration of a set A depends only on the number "
                    + "of cells of A. A cell outside A has the value 1 in both configurations; removing such "
                    + "cells one after another leaves |A| cells, all of them flipped. The f_N need not be "
                    + "marginal readings here."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-mixture-flip"),
                DeclarationHandle.Create(Prefix + "mixture_momentWeight_one_signFlip"),
                H("The weights of a sequence reproduce the sequence"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, ForallCells, ForallSet,
                    Mixture(N), Pair(D(1), SignFlip(A)), Sp, Eq, Sp, Term(Card(A))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Give every set S of cells the weight p_m(N, |S|) and take the mixture of the products of cell "
                    + "overlaps. Its value is the image of the polynomial prod_a (k_a + (1 - k_a) X) under "
                    + "the linear functional that sends X^k to m_k. When the cells of A are flipped, "
                    + "k_a = 0 on A and k_a = 1 elsewhere, the polynomial is X^|A| and the value is m_|A|. "
                    + "No condition on m is needed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-mixture-restriction"),
                DeclarationHandle.Create(Prefix + "mixture_momentWeight_succ_of_eq"),
                H("The mixtures of a sequence can be restricted"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, Restriction(Mixture(NPlusOne), Mixture(N))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If the configurations agree in cell a, then k_a = 1 and the factor of cell a in the "
                    + "polynomial prod_a (k_a + (1 - k_a) X) is 1, so the polynomial is that of the other N "
                    + "cells. Again m is any real sequence."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-from-sequence"),
                DeclarationHandle.Create(Prefix + "isConsistentFamily"),
                H("A fair moment sequence gives a consistent family"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, Fair(M), Sp, Implies, Sp, Consistent(MixtureFamily)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The restriction property holds for every sequence. Nonnegative weights give nonnegative "
                    + "Gram forms, and every mixture is invariant under translation. If only cell a differs "
                    + "from the configuration of ones, the polynomial is k_a + (1 - k_a) X and the value is "
                    + "m_0 k_a + m_1 (1 - k_a), which is k_a because m_0 = 1 and m_1 = 0."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-mixture"),
                DeclarationHandle.Create(Prefix + "eq_mixture"),
                H("The flip values determine the family"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(Family), Sp, Implies, Esc, ForallCells,
                    Member(N), Sp, Eq, Sp,
                    Subscript(Op("mixture"), Seq(Open, S, Sp, Mapsto, Sp,
                        Subscript(F.Id("p"), Seq(Op("flipValue"), Open, Family, Close)),
                        Pair(N, Card(S)), Close))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every member of a consistent family is the mixture with the weights of the sequence of flip "
                    + "values of the family. A marginal reading is determined by its values at the "
                    + "configuration of ones and the flip configurations, and at the flip configuration of A "
                    + "both sides equal the flip value of order |A|."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-order"),
                DeclarationHandle.Create(Prefix + "comp_perm"),
                H("The order of the cells does not matter"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(Family), Sp, Implies, Esc, ForallCells,
                    Forall, Sp, SigmaLower, Sp, InMacro, Sp, Op("Perm"), Open, Fin(N), Close, Comma, Esc,
                    Forall, Sp, X, Comma, Sp, Y, Colon, Fin(N), Sp, To, Sp, Unit, Comma, Esc,
                    Member(N), Pair(Seq(X, Sp, Circ, Sp, SigmaLower), Seq(Y, Sp, Circ, Sp, SigmaLower)), Sp, Eq, Sp,
                    Member(N), Pair(X, Y)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Renumbering the cells does not change any reading of a consistent family, although the "
                    + "definition does not ask for this. The weight of a set of cells depends only on the "
                    + "number of its cells, so the mixture does not see the order."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-to-sequence"),
                DeclarationHandle.Create(Prefix + "isFairMomentSequence"),
                H("The flip values form a fair moment sequence"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(Family), Sp, Implies, Sp, Fair(Seq(Op("flipValue"), Open, Family, Close))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With no cell flipped, the one-cell member reads k(1, 1) = 1, and this is the flip value of order "
                    + "zero. The flip value of order one is k(1, -1) = 0. The weights are nonnegative because "
                    + "f_N is the mixture with these weights and has nonnegative Gram forms."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-mixture-criterion"),
                DeclarationHandle.Create(Prefix + "isConsistentFamily_mixture_iff"),
                H("When the mixtures of a sequence form a consistent family"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, Consistent(MixtureFamily), Sp, Iff, Sp, Fair(M)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The flip values of the family of mixtures of a sequence m are the terms of m, so the two "
                    + "preceding results are converse to each other."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-sequence-classification"),
                DeclarationHandle.Create(Prefix + "isConsistentFamily_iff"),
                H("Consistent families correspond to fair moment sequences"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Family, Comma, Sp, Consistent(Family), Sp, Iff, Esc,
                    Exists, Bang, Sp, M, Colon, Naturals, Sp, To, Sp, Reals, Comma, Sp,
                    Fair(M), Sp, Land, Sp, MemberIsMixture))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The family is the sequence of its flip values and nothing else: a consistent family has "
                    + "exactly one fair moment sequence m with f_N the mixture for the weights p_m(N, |S|), and "
                    + "every fair moment sequence arises."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-reading-mixture"),
                DeclarationHandle.Create(Prefix + "exchangeableReading_eq_mixture_momentWeight"),
                H("The readings of a measure as mixtures of its moments"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallMeasure, ForallSequence,
                    Finite, Sp, Implies, Sp, Carried(Mu), Sp, Implies, Sp, MomentsAreTerms, Sp, Implies, Esc,
                    ForallCells, Exch(Mu), Sp, Eq, Sp, Mixture(N)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The reading exch^(N)_mu(x, y) is the average over mu of the independent-cell reading "
                    + "prod_a (k_a + q (1 - k_a)). For a finite measure carried by [-1, 1] it is the mixture with "
                    + "the weights of the moment sequence of mu. In the display m is the sequence of moments; "
                    + "the Lean statement inserts it directly. Both sides are mixtures and have the "
                    + "moment of order |A| as value at the flip configuration of A."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-reading-criterion"),
                DeclarationHandle.Create(Prefix + "isConsistentFamily_exchangeableReading_iff"),
                H("When the readings of a measure form a consistent family"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallMeasure, Carried(Mu), Sp, Implies, Esc,
                    Open, Consistent(Seq(N, Sp, Mapsto, Sp, Exch(Mu))), Sp, Iff, Sp,
                    Op("toReal"), Open, Mass(Mu, Reals), Close, Sp, Eq, Sp, D(1), Sp, Land, Sp, MeanZero, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a measure carried by [-1, 1] the readings form a consistent family exactly when "
                        + "the total mass is one and the mean is zero; toReal(mu(R)) = 1 is the same as "
                        + "mu(R) = 1. The restriction property holds for every measure. By the earlier "
                        + "criterion for a single N the one-cell reading is a marginal reading only under these two "
                        + "conditions, and under them every member is one.")),
                    Paragraph(Text(
                        "The point mass at q = 1 shows that the mean matters. It is a probability measure with "
                        + "mean one, and its readings are constant equal to 1 for every N, so its one-cell "
                        + "member is not the single-cell reading, which is 0 at 1 and -1. Twice the point mass "
                        + "at 0 has mean zero but mass two and gives the value 2 at equal configurations. "
                        + "These examples are checked by hand and not part of the formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-match"),
                DeclarationHandle.Create(Prefix + "eq_exchangeableReading_iff"),
                H("A measure gives the family exactly when its moments are the flip values"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallMeasure, Consistent(Family), Sp, Implies, Sp, Carried(Mu), Sp, Implies, Esc,
                    Open, MembersAreReadings(Mu), Sp, Iff, Sp,
                    Open, ForallOrder, Moment, Sp, Eq, Sp, FlipValue(K), Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The flip value of order k of the readings of mu is the k-th moment of mu. Conversely, if "
                    + "the moments are the flip values, the moment of order zero is 1, so mu is a probability "
                    + "measure, and the reading of N cells is the mixture with the weights of this common "
                    + "sequence. Neither the mass nor the mean of mu is assumed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-sequence-measure"),
                DeclarationHandle.Create(Prefix + "isFairMomentSequence_iff_existsUnique_measure"),
                H("Fair moment sequences are moments of mean-zero laws"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallSequence, Fair(M), Sp, Iff, Esc,
                    Term(D(1)), Sp, Eq, Sp, D(0), Sp, Land, Sp,
                    Exists, Bang, Sp, Mu, Sp, InMacro, Sp, Measures, Comma, Sp,
                    MassOne, Sp, Land, Sp, Carried(Mu), Sp, Land, Sp, MomentsAreTerms))),
                AssessedProvenance.FromRepo(MomentTheorem),
                Blocks(Paragraph(Text(
                    "This is the Hausdorff moment theorem on [-1, 1] for probability measures, proved in the "
                    + "module D5/S3/Analysis/HausdorffMomentInterval, together with the condition m_1 = 0 on "
                    + "the mean. The factor 2^(-N) between the two kinds of weights does not change their sign."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-carrier"),
                DeclarationHandle.Create(Prefix + "ae_mem_Icc_of_eq"),
                H("Every measure that gives the family is carried by [-1, 1]"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(Family), Sp, Implies, Esc,
                    Forall, Sp, Nu, Sp, InMacro, Sp, Measures, Comma, Sp,
                    MembersAreReadings(Nu), Sp, Implies, Sp, Carried(Nu)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Nothing is assumed about the measure nu on the real line, neither finite mass nor a bounded "
                    + "carrier. The member of zero cells is the constant one, so nu has total mass one. If every "
                    + "cell reads k = 1/2, the member of N cells is the N-th moment of (1 + q)/2, which is "
                    + "positive and at most 1 for a consistent family. An integral that does not exist counts "
                    + "as 0, so these moments exist, and because they stay bounded, |(1 + q)/2| <= 1 almost "
                    + "everywhere. Hence q is bounded, its moments exist, and they are the flip values. "
                    + "Those of even order are at most 1, which forces |q| <= 1 almost everywhere."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-measure"),
                DeclarationHandle.Create(Prefix + "exists_measure"),
                H("Every consistent family comes from exactly one measure"),
                StatementSource.FromAuthor(Disp(Seq(Consistent(Family), Sp, Implies, Esc, OnlyMeasure))),
                AssessedProvenance.FromRepo(SymmetricMeasures),
                Blocks(Paragraph(Text(
                    "A consistent family is the family of readings of a probability measure mu with mean zero "
                    + "carried by [-1, 1]. The uniqueness holds among all measures on the real line, not only "
                    + "among probability measures on the interval: a measure nu gives the readings of the family "
                    + "exactly when nu = mu. The member of zero cells fixes the total mass of nu, and the bounded "
                    + "moments of (1 + q)/2 and of q force nu to be carried by [-1, 1]. There the moments, "
                    + "which are the flip values, determine the measure."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-families-classification"),
                DeclarationHandle.Create(Prefix + "isConsistentFamily_iff_exists_measure"),
                H("Consistent families are the mean-zero laws on [-1, 1]"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Family, Comma, Sp, Consistent(Family), Sp, Iff, Esc, OnlyMeasure))),
                AssessedProvenance.FromRepo(SymmetricMeasures),
                Blocks(
                    Paragraph(Text(
                        "The consistent families are exactly the families f_N(x, y) = integral of "
                        + "prod_a (k_a + q (1 - k_a)) d mu(q) for a probability measure mu on [-1, 1] with mean "
                        + "zero, and no other measure on the real line gives the same readings. In words: one "
                        + "number q is drawn from mu, the factors k_a + q (1 - k_a) of the cells are multiplied "
                        + "with this q, and the result is averaged. For q < 0 a single factor can be negative, "
                        + "so a factor is not a probability.")),
                    Paragraph(Text(
                        "A close classical result is de Finetti's theorem in the form of Hewitt and Savage (1955): "
                        + "under a regularity hypothesis on the factor, a probability measure on the product of a "
                        + "sequence of copies that is invariant under permutations of finitely many factors is a "
                        + "mixture of product measures. Here the objects are readings, kernels on configurations of "
                        + "quaternion cells, permutation invariance is not assumed but follows from the "
                        + "restriction property, and the mixing measure is on [-1, 1] and has mean zero. The "
                        + "proof uses the Hausdorff moment theorem and not the theorem of Hewitt and Savage.")),
                    Paragraph(Text(
                        "Examples checked by hand and not part of the formal statement. The point mass at 0 gives "
                        + "the product reading prod_a k_a, with the flip values 1, 0, 0, ... The fair coin on "
                        + "{-1, 1} gives the tensor reading (1 + prod_a inner(x_a, y_a))/2, because the "
                        + "factor k + q (1 - k) is 1 for q = 1 and 2k - 1 = inner(x_a, y_a) for "
                        + "q = -1; its flip values are 1, 0, 1, 0, 1, ... For one cell both are k. The module "
                        + "D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers proves what the flip "
                        + "value of order two decides about a family.")),
                    Paragraph(Text(
                        "A single marginal reading need not belong to a consistent family. For two cells "
                        + "(inner(x_0, y_0) + inner(x_1, y_1))/2 is a marginal reading, the mixture with weight 1/2 "
                        + "on each single cell. Its value with both cells flipped is -1, but in a consistent "
                        + "family this value is the integral of q^2 and cannot be negative. This is also "
                        + "checked by hand."))),
                DescribeRole.Theorem))));
}
