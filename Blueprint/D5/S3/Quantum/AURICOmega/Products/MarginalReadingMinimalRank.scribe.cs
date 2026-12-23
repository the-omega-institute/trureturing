using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingMinimalRankDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Inner(Formula left, Formula right) => Seq(Langle, Sp, left, Comma, Sp, right, Sp, Rangle);

    private static Formula Half(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Unit { get; } = Seq(Operatorname, Grp(F.Id("unitary")), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula Fin(Formula size) => Seq(Operatorname, Grp(F.Id("Fin")), Sp, size);

    private static Formula Cells(Formula size) => Seq(Fin(size), Sp, To, Sp, Unit);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula C { get; } = F.Id("c");

    private static Formula S { get; } = F.Id("S");

    private static Formula A { get; } = F.Id("A");

    private static Formula T { get; } = F.Id("T");

    private static Formula R { get; } = F.Id("r");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula Other { get; } = F.Id("b");

    private static Formula Weights(Formula size) => Seq(Superscript(D(2), Fin(size)), Sp, To, Sp, Reals);

    private static Formula Value(Formula set) => Seq(C, Open, set, Close);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula Choose(Formula n) =>
        Seq(Operatorname, Grp(F.Id("C")), Open, n, Comma, Sp, D(2), Close);

    private static Formula Flip(Formula set) =>
        Seq(Operatorname, Grp(F.Id("signFlip")), Open, set, Close);

    private static Formula Mixture { get; } =
        Subscript(Seq(Operatorname, Grp(F.Id("mixture"))), C);

    private static Formula FlipValue(Formula set) => Seq(Mixture, Pair(D(1), Flip(set)));

    private static Formula Over(Formula set, Formula size) => Subscript(Sum, Seq(set, Sp, Subseteq, Sp, Fin(size)));

    private static Formula OverWith(Formula size, Formula condition) =>
        Subscript(Sum, Seq(S, Sp, Subseteq, Sp, Fin(size), Comma, Sp, condition));

    private static Formula ForallSets(Formula set, Formula size) =>
        Seq(Forall, Sp, set, Sp, Subseteq, Sp, Fin(size), Comma, Sp);

    private static Formula FlipsNonneg(Formula size) =>
        Seq(Open, ForallSets(A, size), D(0), Sp, Le, Sp, FlipValue(A), Close);

    private static Formula FairLaw { get; } = Seq(Operatorname, Grp(F.Id("IsFairLaw")), Open, C, Close);

    private static Formula WeightsOn(Formula size) => Seq(Forall, Sp, C, Colon, Weights(size), Comma, Esc);

    private static Formula CellsN { get; } = Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula Rank(Formula size) =>
        Seq(OverWith(size, Seq(D(0), Sp, Lt, Sp, Value(S))), Sp, Superscript(D(4), Card(S)));

    private static Formula Bound { get; } = Seq(D(1), Sp, Plus, Sp, D(1, 6), Sp, Choose(N));

    private static Formula Marginal(Formula reading) =>
        Seq(Operatorname, Grp(F.Id("IsMarginalReading")), Open, reading, Close);

    private static Formula Readings(Formula size) =>
        Seq(Forall, Sp, Kappa, Colon, Open, Cells(size), Close, Sp, To, Sp, Open, Cells(size), Close, Sp, To, Sp,
            Reals, Comma, Esc);

    private static Formula Nonneg { get; } =
        Seq(Open, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, D(0), Sp, Le, Sp, Kappa, Pair(X, Y), Close);

    private static Formula Feature(Formula size, Formula dim) =>
        Seq(Exists, Sp, Varphi, Colon, Open, Cells(size), Close, Sp, To, Sp, Superscript(Reals, dim), Comma, Sp,
            Forall, Sp, X, Comma, Sp, Y, Comma, Sp, Kappa, Pair(X, Y), Sp, Eq, Sp,
            Inner(Seq(Varphi, Open, X, Close), Seq(Varphi, Open, Y, Close)));

    private static Formula Overlap(Formula index) =>
        Inner(Subscript(X, index), Subscript(Y, index));

    private static Formula EvenLaw(Formula weight) =>
        Seq(C, Sp, Eq, Sp, Open, S, Sp, Mapsto, Sp,
            Begin, Grp(F.Id("cases")),
            weight, Sp, Amp, Sp, Seq(Operatorname, Grp(F.Id("Even")), Open, Card(S), Close), Comma, RowBreak,
            D(0), Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")),
            End, Grp(F.Id("cases")), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every feature map of a nonnegative marginal reading of N >= 1 unit-quaternion cells has "
        + "dimension at least 1 + 16 C(N, 2); this bound is the least dimension exactly for two and "
        + "three cells, where it is 17 and 49 and is attained by one reading each.",
        H("Least feature rank of nonnegative marginal readings"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-le-empty"),
                DeclarationHandle.Create(Prefix + "le_empty"),
                H("The empty set carries the largest weight"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, WeightsOn(N),
                    FlipsNonneg(N), Sp, Implies, Sp,
                    ForallSets(S, N), Value(S), Sp, Le, Sp, Value(Emptyset)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A marginal reading of N unit-quaternion cells is mixture_c for a unique fair law c: "
                        + "nonnegative weights c(S) on the sets S of cells such that, for every cell, the sets "
                        + "containing it and the sets missing it each carry total weight 1/2. Its values at "
                        + "the flip configurations, mixture_c(1, signFlip(A)), the sum over S of "
                        + "c(S) (-1)^|S cap A|, are its flip values. By the least-value theorem for marginal "
                        + "readings, the least value of the reading is its least flip value, so the reading "
                        + "is nonnegative everywhere exactly when every flip value is nonnegative. For "
                        + "nonnegative weights the least dimension of a real Euclidean space carrying a "
                        + "feature map of mixture_c is the rank of c, the sum of 4^|S| over the sets S of "
                        + "positive weight. This page bounds the rank of nonnegative marginal readings.")),
                    Paragraph(Text(
                        "Why ask for nonnegative values. The reading of a ternary comparison structure is "
                        + "nonnegative, so a reading used as a comparison reading must be. Without this "
                        + "condition smaller ranks occur: for two cells, the fair law with weight 1/2 on each "
                        + "single cell has rank 4 + 4 = 8 and the flip value -1 at the set of both cells.")),
                    Paragraph(Text(
                        "For all real weights c with nonnegative flip values, no set of cells carries "
                        + "more weight than the empty set. Neither fairness nor nonnegative weights are "
                        + "assumed. The flip values determine the weights by the inversion "
                        + "2^N c(S) = sum over A of (-1)^|S cap A| mixture_c(1, signFlip(A)). Subtracting "
                        + "the case S = empty set gives 2^N (c(empty set) - c(S)) as the sum of the flip "
                        + "values with the factors 1 - (-1)^|S cap A|, which are 0 or 2.")),
                    Paragraph(Text(
                        "The hypothesis is needed; this example is checked by hand and is not part of "
                        + "the formal statement. The fair law on two cells with weight 1/2 on each single "
                        + "cell has c({0}) = 1/2 > 0 = c(empty set) and the flip value -1 at {0, 1}."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-eq-empty-iff"),
                DeclarationHandle.Create(Prefix + "eq_empty_iff"),
                H("When a set carries as much weight as the empty set"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, WeightsOn(N),
                    FlipsNonneg(N), Sp, Implies, Esc,
                    ForallSets(S, N),
                    Open, Value(S), Sp, Eq, Sp, Value(Emptyset), Sp, Iff, Sp,
                    ForallSets(A, N),
                    Operatorname, Grp(F.Id("Odd")), Open,
                    Lvert, Sp, OpenBrace, Cell, Sp, InMacro, Sp, S, Sp, Mid, Sp, Cell, Sp, InMacro, Sp, A,
                    CloseBrace, Sp, Rvert, Close, Sp, Implies, Sp,
                    FlipValue(A), Sp, Eq, Sp, D(0), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Under nonnegative flip values, the set S carries the same weight as the empty "
                        + "set exactly when the flip value vanishes at every set A that meets S in an "
                        + "odd number of cells. In the sum above the terms with even intersection vanish "
                        + "and the others are twice a nonnegative flip value, so the sum is zero exactly "
                        + "when each of these flip values is zero. The direction from the vanishing flip "
                        + "values to equal weights holds for all weights; the converse needs the "
                        + "hypothesis (checked by hand and not part of the formal statement: for two "
                        + "cells, flip value 1 at {0} and -1 at {0, 1} give c({0}) = c(empty set)).")),
                    Paragraph(Text(
                        "For the uniform weights 2^(-N) every flip value except the one at the empty set "
                        + "vanishes, and all weights are equal, as the statement requires."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-empty-lower-bound"),
                DeclarationHandle.Create(Prefix + "one_le_two_pow_mul_empty"),
                H("The weight of the empty set is at least 2^(-N)"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, WeightsOn(N),
                    Open, Over(S, N), Sp, Value(S), Sp, Eq, Sp, D(1), Close, Sp, Land, Sp,
                    FlipsNonneg(N), Sp, Implies, Esc,
                    D(1), Sp, Le, Sp, Superscript(D(2), N), Sp, Value(Emptyset), Sp, Land, Sp,
                    Open, Superscript(D(2), N), Sp, Value(Emptyset), Sp, Eq, Sp, D(1), Sp, Iff, Sp,
                    ForallSets(S, N), Value(S), Sp, Eq, Sp, Half(D(1), Superscript(D(2), N)), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For weights of total one with nonnegative flip values, the empty set carries "
                        + "weight at least 2^(-N), with equality exactly for the uniform weights 2^(-N) "
                        + "on all 2^N sets. Summing c(S) <= c(empty set) over the 2^N sets gives "
                        + "1 <= 2^N c(empty set); equality forces every inequality to be an equality. "
                        + "Every fair law with N >= 1 has total weight one, split at any cell into the "
                        + "sets that contain it and those that miss it, so a nonnegative marginal "
                        + "reading always gives the empty set positive weight.")),
                    Paragraph(Text(
                        "Both hypotheses are needed; the examples are checked by hand and are not part "
                        + "of the formal statement. Weight 0 everywhere has nonnegative flip values and "
                        + "c(empty set) = 0. The two-cell law with weight 1/2 on each single cell has "
                        + "total one and c(empty set) = 0, with a negative flip value."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-mean-size"),
                DeclarationHandle.Create(Prefix + "sum_mul_card"),
                H("The mean size of a set is N/2"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, WeightsOn(N),
                    Open, Forall, Sp, Cell, Sp, InMacro, Sp, Fin(N), Comma, Sp,
                    OverWith(N, Seq(Cell, Sp, InMacro, Sp, S)), Sp, Value(S), Sp, Eq, Sp, Half(D(1), D(2)),
                    Close, Sp, Implies, Sp,
                    Over(S, N), Sp, Value(S), Sp, Card(S), Sp, Eq, Sp, Half(N, D(2))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "If the sets containing each cell carry total weight 1/2, in particular for "
                        + "every fair law, the weights times the sizes of the sets add up to N/2. Count "
                        + "the pairs (a, S) with a in S once by sets and once by cells. For a fair law "
                        + "the weights form a probability distribution on the sets, and a set drawn from "
                        + "it has mean size N/2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-pair-flip"),
                DeclarationHandle.Create(Prefix + "mixture_one_flip_pair"),
                H("The flip value of a pair of cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, WeightsOn(N),
                    Forall, Sp, Cell, Comma, Sp, Other, Sp, InMacro, Sp, Fin(N), Comma, Sp,
                    Cell, Sp, Neq, Sp, Other, Sp, Implies, Esc,
                    FlipValue(Seq(OpenBrace, Cell, Comma, Sp, Other, CloseBrace)), Sp, Eq, Sp,
                    Over(S, N), Sp, Value(S), Sp, Minus, Sp,
                    D(2), Sp, OverWith(N, Seq(Cell, Sp, InMacro, Sp, S)), Sp, Value(S), Sp, Minus, Sp,
                    D(2), Sp, OverWith(N, Seq(Other, Sp, InMacro, Sp, S)), Sp, Value(S), Sp, Plus, Sp,
                    D(4), Sp, OverWith(N, Seq(Cell, Sp, InMacro, Sp, S, Sp, Land, Sp, Other, Sp, InMacro, Sp, S)),
                    Sp, Value(S)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For any real weights and two distinct cells a and b, the sign "
                        + "(-1)^|S cap {a, b}| is the product of 1 - 2 [a in S] and 1 - 2 [b in S]. "
                        + "Expanding the product gives the formula. No hypothesis on the weights is "
                        + "needed.")),
                    Paragraph(Text(
                        "For a fair law the total weight is one and each single-cell sum is 1/2, so the "
                        + "flip value of the pair is 4 w - 1, where w is the weight of the sets "
                        + "containing both cells. A nonnegative flip value therefore puts weight at "
                        + "least 1/4 on the sets containing any given pair, and in particular some set "
                        + "of positive weight contains both cells. This consequence is used inside the "
                        + "proofs below and is not a separate formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-large-set"),
                DeclarationHandle.Create(Prefix + "exists_lt_two_mul_card"),
                H("Some set of positive weight contains more than half of the cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, WeightsOn(N),
                    FairLaw, Sp, Land, Sp, D(0), Sp, Lt, Sp, N, Sp, Land, Sp,
                    FlipsNonneg(N), Sp, Implies, Esc,
                    Exists, Sp, S, Sp, Subseteq, Sp, Fin(N), Comma, Sp,
                    D(0), Sp, Lt, Sp, Value(S), Sp, Land, Sp, N, Sp, Lt, Sp, D(2), Sp, Card(S)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a fair law on N >= 1 cells with nonnegative flip values, some set of "
                        + "positive weight contains more than half of the cells. The weighted mean size "
                        + "is N/2, and the empty set, of size 0, carries positive weight; if every set "
                        + "of positive weight had at most N/2 cells, the mean would be smaller than "
                        + "N/2.")),
                    Paragraph(Text(
                        "Each hypothesis is needed; the examples are checked by hand and are not part of "
                        + "the formal statement. For N = 0 the only set is the empty set. For two cells, "
                        + "the law with weight 1/2 on each single cell has no set of positive weight with "
                        + "more than one cell, and a negative flip value."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-bound-by-set"),
                DeclarationHandle.Create(Prefix + "add_sixteen_mul_choose_sub_le"),
                H("A lower bound on the rank from one set of positive weight"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, WeightsOn(N),
                    FairLaw, Sp, Land, Sp, FlipsNonneg(N), Sp, Implies, Esc,
                    ForallSets(T, N),
                    Open, Exists, Sp, Cell, Sp, InMacro, Sp, T, Close, Sp, Land, Sp,
                    D(0), Sp, Lt, Sp, Value(T), Sp, Implies, Esc,
                    D(1), Sp, Plus, Sp, Superscript(D(4), Card(T)), Sp, Plus, Sp,
                    D(1, 6), Sp, Open, Choose(N), Sp, Minus, Sp, Choose(Card(T)), Close, Sp, Le, Sp,
                    Rank(N)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here C(n, 2) = n (n - 1)/2 is the number of pairs of n cells, and the "
                        + "difference is a difference of natural numbers; it is never truncated, since "
                        + "|T| <= N. For a fair law with nonnegative flip values and a nonempty set T of "
                        + "positive weight, the rank is at least 1 + 4^|T| + 16 (C(N, 2) - C(|T|, 2)).")),
                    Paragraph(Text(
                        "The empty set has positive weight and contributes 1 to the rank, and T "
                        + "contributes 4^|T|. Every pair of cells lies in a set of positive weight, by "
                        + "the pair formula. The pairs inside T are C(|T|, 2) of them; the remaining "
                        + "C(N, 2) - C(|T|, 2) pairs lie in the other nonempty sets of positive weight, "
                        + "and a set of k cells contains C(k, 2) pairs while contributing 4^k >= "
                        + "16 C(k, 2) to the rank.")),
                    Paragraph(Text(
                        "Checked by hand and not part of the formal statement: taking for T a set of "
                        + "positive weight with more than N/2 cells, the bound grows at least like "
                        + "4^(floor(N/2) + 1), much faster than 16 C(N, 2). For four cells it gives "
                        + "rank >= 1 + 64 + 16 * 3 = 113 when |T| = 3 and rank >= 257 when |T| = 4."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-general-bound"),
                DeclarationHandle.Create(Prefix + "one_add_sixteen_mul_choose_le"),
                H("The general bound 1 + 16 C(N, 2) and its equality case"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, WeightsOn(N),
                    FairLaw, Sp, Land, Sp, D(0), Sp, Lt, Sp, N, Sp, Land, Sp,
                    FlipsNonneg(N), Sp, Implies, Esc,
                    Bound, Sp, Le, Sp, Rank(N), Sp, Land, Esc,
                    Open, Rank(N), Sp, Eq, Sp, Bound, Sp, Implies, Sp,
                    N, Sp, Eq, Sp, D(2), Sp, Lor, Sp, N, Sp, Eq, Sp, D(3), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a fair law on N >= 1 cells with nonnegative flip values, the rank is at "
                        + "least 1 + 16 C(N, 2) = 1 + 8 N (N - 1), and equality is possible only for two "
                        + "or three cells. Take a set T of positive weight with more than N/2 cells. "
                        + "Since 4^k >= 16 C(k, 2) for every k, the bound from T is at least "
                        + "1 + 16 C(N, 2). The inequality 4^k >= 16 C(k, 2) is strict unless k = 2, and "
                        + "|T| = 2 together with N < 2 |T| <= 2 N leaves only N = 2 and N = 3. Checked "
                        + "by hand and not part of the formal statement: for N = 1 the bound by the set "
                        + "{0} gives rank at least 5.")),
                    Paragraph(Text(
                        "In words, checked by hand and not part of the formal statement: every pair of "
                        + "cells must lie in a set of positive weight, the "
                        + "cheapest way to cover a pair is a two-cell set of cost 16, and a law cannot "
                        + "consist of the empty set and pairs alone once N >= 4, since its mean size "
                        + "would then be below N/2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-two-cells-law"),
                DeclarationHandle.Create(Prefix + "rank_eq_seventeen_iff"),
                H("Two cells: rank 17 only for the tensor law"),
                StatementSource.FromAuthor(Disp(Seq(
                    WeightsOn(D(2)),
                    FairLaw, Sp, Land, Sp, FlipsNonneg(D(2)), Sp, Implies, Esc,
                    Open, Rank(D(2)), Sp, Eq, Sp, D(1, 7), Sp, Iff, Sp, EvenLaw(Half(D(1), D(2))), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A fair law on two cells with nonnegative flip values has rank 17 exactly when "
                        + "it is the tensor law, with weight 1/2 on the empty set and on the set of both "
                        + "cells. Both of these sets have positive weight, the first because c(empty set) "
                        + ">= 1/4 and the second because the pair flip value is 4 c({0, 1}) - 1 >= 0, so "
                        + "the rank is 17 + 4 [c({0}) > 0] + 4 [c({1}) > 0]. Rank 17 forces the single "
                        + "cells to weight zero, and fairness then gives the tensor law."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-three-cells-law"),
                DeclarationHandle.Create(Prefix + "rank_eq_fortyNine_iff"),
                H("Three cells: rank 49 only for the even law"),
                StatementSource.FromAuthor(Disp(Seq(
                    WeightsOn(D(3)),
                    FairLaw, Sp, Land, Sp, FlipsNonneg(D(3)), Sp, Implies, Esc,
                    Open, Rank(D(3)), Sp, Eq, Sp, D(4, 9), Sp, Iff, Sp, EvenLaw(Half(D(1), D(4))), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A fair law on three cells with nonnegative flip values has rank 49 exactly when "
                        + "it is the even law, with weight 1/4 on the empty set and on each of the three "
                        + "pairs. If the set of all three cells had positive weight, the rank would be at "
                        + "least 1 + 64. Otherwise every pair carries weight at least 1/4 by the pair "
                        + "formula, so the rank is 49 plus 4 for each single cell of positive weight. "
                        + "Rank 49 forces the single cells to weight zero, and the three fairness "
                        + "equations then give weight 1/4 to each pair and to the empty set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-dimension-bound"),
                DeclarationHandle.Create(Prefix + "one_add_sixteen_mul_choose_le_dim"),
                H("Every feature map has dimension at least 1 + 16 C(N, 2)"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, D(0), Sp, Lt, Sp, N, Sp, Implies, Esc,
                    Readings(N),
                    Marginal(Kappa), Sp, Land, Sp, Nonneg, Sp, Implies, Esc,
                    Forall, Sp, R, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Forall, Sp, Varphi, Colon, Open, Cells(N), Close, Sp, To, Sp, Superscript(Reals, R), Comma, Esc,
                    Open, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, Kappa, Pair(X, Y), Sp, Eq, Sp,
                    Inner(Seq(Varphi, Open, X, Close), Seq(Varphi, Open, Y, Close)), Close, Sp, Implies, Sp,
                    Bound, Sp, Le, Sp, R))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Every feature map of a nonnegative marginal reading of N >= 1 unit-quaternion "
                        + "cells into a real Euclidean space has dimension at least 1 + 16 C(N, 2). The "
                        + "reading is mixture_c for a fair law c, its flip values are its values at the "
                        + "flip configurations and hence nonnegative, and the dimension is at least the "
                        + "rank of c, which is at least 1 + 16 C(N, 2) by the general bound. Checked by "
                        + "hand and not part of the formal statement: for one cell the bound is 1, while "
                        + "the only marginal reading of one cell, the single-cell reading, has least "
                        + "dimension 5."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-least-dimension"),
                DeclarationHandle.Create(Prefix + "isLeast_feature_dim_iff"),
                H("The bound is the least dimension exactly for two and three cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, D(0), Sp, Lt, Sp, N, Sp, Implies, Esc,
                    Open, Operatorname, Grp(F.Id("IsLeast")), Sp,
                    OpenBrace, R, Sp, InMacro, Sp, Naturals, Sp, Mid, Sp,
                    Exists, Sp, Kappa, Comma, Sp, Marginal(Kappa), Sp, Land, Sp, Nonneg, Sp, Land, Esc,
                    Feature(N, R), CloseBrace, Sp, Open, Bound, Close, Sp, Iff, Sp,
                    N, Sp, Eq, Sp, D(2), Sp, Lor, Sp, N, Sp, Eq, Sp, D(3), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For N >= 1 cells, 1 + 16 C(N, 2) is the least dimension of a real Euclidean "
                        + "space carrying a feature map of some nonnegative marginal reading exactly when "
                        + "N = 2 or N = 3. The least dimensions are then 17 for two cells and 49 for "
                        + "three cells. One direction is the equality case of the general bound; the "
                        + "other is given by the tensor law of two cells and the even law of three "
                        + "cells, whose ranks are 17 and 49.")),
                    Paragraph(Text(
                        "What is not known here. For four or more cells the least dimension is not "
                        + "determined by the formal statements of this module, which give only the lower "
                        + "bound by a set of positive weight. Checked "
                        + "by hand and not part of the formal statement: for four cells the fair law "
                        + "with weight 1/4 on each of the sets empty, {0, 1, 2}, {0, 3} and {1, 2, 3} "
                        + "has flip values 0 and 1 only and rank 1 + 64 + 16 + 64 = 145, and the formal "
                        + "bounds give at least 113, so the least dimension for four cells lies between "
                        + "113 and 145. An exhaustive search in exact rational arithmetic over all supports "
                        + "of rank at most 145, also a computation that is not part of the formal "
                        + "statement, found no fair law with nonnegative flip values of rank below 145 "
                        + "and exactly six of rank 145, obtained from this one by renaming the cells. "
                        + "The least dimension for five or more cells is open here."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-two-cells"),
                DeclarationHandle.Create(Prefix + "exists_feature_seventeen_iff"),
                H("Two cells: only the tensor reading has a 17-dimensional feature map"),
                StatementSource.FromAuthor(Disp(Seq(
                    Readings(D(2)),
                    Marginal(Kappa), Sp, Land, Sp, Nonneg, Sp, Implies, Esc,
                    Open, Open, Feature(D(2), D(1, 7)), Close, Sp, Iff, Sp,
                    Kappa, Sp, Eq, Sp, Subscript(Tau, D(2)), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A nonnegative marginal reading of two unit-quaternion cells has a feature map "
                        + "into 17-dimensional real Euclidean space exactly when it is the tensor reading "
                        + "tau_2(x, y) = (1 + inner(x_0, y_0) inner(x_1, y_1))/2, the mixture of the "
                        + "tensor law. The tensor reading has least dimension 1 + 4^2 = 17."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-minimal-rank-three-cells"),
                DeclarationHandle.Create(Prefix + "exists_feature_fortyNine_iff"),
                H("Three cells: only the even reading has a 49-dimensional feature map"),
                StatementSource.FromAuthor(Disp(Seq(
                    Readings(D(3)),
                    Marginal(Kappa), Sp, Land, Sp, Nonneg, Sp, Implies, Esc,
                    Open, Open, Feature(D(3), D(4, 9)), Close, Sp, Iff, Esc,
                    Kappa, Sp, Eq, Sp, Open, Pair(X, Y), Sp, Mapsto, Sp,
                    Half(Seq(D(1), Sp, Plus, Sp, Overlap(D(0)), Sp, Overlap(D(1)), Sp, Plus, Sp,
                        Overlap(D(0)), Sp, Overlap(D(2)), Sp, Plus, Sp, Overlap(D(1)), Sp, Overlap(D(2))), D(4)),
                    Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A nonnegative marginal reading of three unit-quaternion cells has a feature map "
                        + "into 49-dimensional real Euclidean space exactly when it is the even reading "
                        + "(1 + p_0 p_1 + p_0 p_2 + p_1 p_2)/4 with p_a = inner(x_a, y_a), the mixture of "
                        + "the even law with weight 1/4 on the empty set and on each pair. Its flip "
                        + "values are 1 at the empty set and at the set of all three cells and 0 "
                        + "elsewhere, so it is nonnegative; checked by hand and not part of the formal "
                        + "statement, it reads one exactly when y = x or y = -x."))),
                DescribeRole.Theorem))));
}
