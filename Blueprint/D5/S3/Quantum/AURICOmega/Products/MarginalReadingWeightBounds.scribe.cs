using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingWeightBoundsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Half(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula N { get; } = F.Id("N");

    private static Formula Fin(Formula size) => Seq(Operatorname, Grp(F.Id("Fin")), Sp, size);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula C { get; } = F.Id("c");

    private static Formula S { get; } = F.Id("S");

    private static Formula A { get; } = F.Id("A");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula Other { get; } = F.Id("b");

    private static Formula Weights(Formula size) => Seq(Superscript(D(2), Fin(size)), Sp, To, Sp, Reals);

    private static Formula Value(Formula set) => Seq(C, Open, set, Close);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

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

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For weights on the sets of N unit-quaternion cells whose flip values are nonnegative, the "
        + "empty set carries the largest weight, at least 2^(-N) for total weight one; a fair law on "
        + "N >= 1 cells has total weight one and mean set size N/2, and some set of positive weight has "
        + "more than N/2 cells.",
        H("Bounds on the weights of a law with nonnegative flip values"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-weight-bounds-le-empty"),
                DeclarationHandle.Create(Prefix + "le_empty"),
                H("The empty set carries the largest weight"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, WeightsOn(N),
                    FlipsNonneg(N), Sp, Implies, Sp,
                    ForallSets(S, N), Value(S), Sp, Le, Sp, Value(Emptyset)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A marginal reading of N unit-quaternion cells is mixture_c for a unique fair "
                        + "law c: nonnegative weights c(S) on the sets S of cells such that, for every "
                        + "cell, the sets containing it and the sets missing it each carry total weight "
                        + "1/2. Its values at the flip configurations, mixture_c(1, signFlip(A)), the sum "
                        + "over S of c(S) (-1)^|S cap A|, are its flip values. By the least-value theorem "
                        + "for marginal readings, the least value of the reading is its least flip "
                        + "value, so the reading is nonnegative everywhere exactly when every flip value "
                        + "is nonnegative. This page collects what nonnegative flip values say about the "
                        + "weights; the least feature rank of nonnegative marginal readings is bounded "
                        + "with these facts on a separate page.")),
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
            Describe.Lean(DescribeId.Create("marginal-reading-weight-bounds-eq-empty-iff"),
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
            Describe.Lean(DescribeId.Create("marginal-reading-weight-bounds-total-weight"),
                DeclarationHandle.Create(Prefix + "sum_eq_one"),
                H("A fair law has total weight one"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, WeightsOn(N),
                    FairLaw, Sp, Implies, Sp,
                    Forall, Sp, Cell, Sp, InMacro, Sp, Fin(N), Comma, Sp,
                    Over(S, N), Sp, Value(S), Sp, Eq, Sp, D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A fair law on N cells has total weight one as soon as there is a cell a: the "
                        + "sets containing a and the sets missing a each carry weight 1/2. For N = 0 a "
                        + "fair law is any nonnegative weight on the empty set, so the existence of a "
                        + "cell is needed; this example is checked by hand and is not part of the formal "
                        + "statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-weight-bounds-empty-lower-bound"),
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
            Describe.Lean(DescribeId.Create("marginal-reading-weight-bounds-empty-positive"),
                DeclarationHandle.Create(Prefix + "empty_pos"),
                H("The empty set has positive weight"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, WeightsOn(N),
                    Open, Over(S, N), Sp, Value(S), Sp, Eq, Sp, D(1), Close, Sp, Land, Sp,
                    FlipsNonneg(N), Sp, Implies, Sp, D(0), Sp, Lt, Sp, Value(Emptyset)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For weights of total one with nonnegative flip values the empty set has positive "
                        + "weight, because 2^N c(empty set) >= 1 by the previous theorem. The two examples "
                        + "given there show that both hypotheses are needed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-weight-bounds-mean-size"),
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
            Describe.Lean(DescribeId.Create("marginal-reading-weight-bounds-pair-flip"),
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
                        + "of positive weight contains both cells. This consequence is used in the proofs "
                        + "of the rank bounds and is not a separate formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-weight-bounds-large-set"),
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
                        + "more than one cell, and a negative flip value. For N >= 1 the weight one on the "
                        + "empty set alone is not fair; all its flip values are 1, and its only set of "
                        + "positive weight has no cell."))),
                DescribeRole.Theorem))));
}
