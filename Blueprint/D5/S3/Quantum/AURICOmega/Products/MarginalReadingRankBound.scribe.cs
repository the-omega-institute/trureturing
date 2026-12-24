using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingRankBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Inner(Formula left, Formula right) => Seq(Langle, Sp, left, Comma, Sp, right, Sp, Rangle);

    private static Formula Unit { get; } = Seq(Operatorname, Grp(F.Id("unitary")), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula FinN { get; } = Seq(Operatorname, Grp(F.Id("Fin")), Sp, N);

    private static Formula Cells { get; } = Seq(FinN, Sp, To, Sp, Unit);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula C { get; } = F.Id("c");

    private static Formula S { get; } = F.Id("S");

    private static Formula R { get; } = F.Id("r");

    private static Formula Value(Formula set) => Seq(C, Open, set, Close);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula Flip(Formula set) =>
        Seq(Operatorname, Grp(F.Id("signFlip")), Open, set, Close);

    private static Formula FlipValue(Formula set) =>
        Seq(Subscript(Seq(Operatorname, Grp(F.Id("mixture"))), C), Pair(D(1), Flip(set)));

    private static Formula RankFactor { get; } = Seq(Operatorname, Grp(F.Id("rankFactor")), Open, N, Close);

    private static Formula Bound { get; } =
        Seq(D(1), Sp, Plus, Sp, Superscript(D(2), Seq(N, Sp, Minus, Sp, D(1))), Sp, RankFactor);

    private static Formula Slope { get; } = Seq(Operatorname, Grp(F.Id("slope")), Open, N, Close);

    private static Formula ParityWeight { get; } = Seq(Operatorname, Grp(F.Id("parityWeight")), Open, N, Close);

    private static Formula DualPoly(Formula size) => Seq(Operatorname, Grp(F.Id("dualPoly")), Pair(N, size));

    private static Formula Congruent(byte residue) => Seq(N, Sp, Equiv, Sp, D(residue), Sp, Pmod, Grp(D(4)));

    private static Formula Rank { get; } =
        Seq(Subscript(Sum, Seq(S, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Lt, Sp, Value(S))), Sp,
            Superscript(D(4), Card(S)));

    private static Formula CellsN { get; } = Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula AtLeastOne { get; } = Seq(D(1), Sp, Le, Sp, N, Sp, Implies, Esc);

    private static Formula K { get; } = F.Id("K");

    private static Formula T { get; } = F.Id("T");

    private static Formula A { get; } = F.Id("A");

    private static Formula SmallK { get; } = F.Id("k");

    private static Formula SymmDiff(Formula first, Formula second) =>
        Seq(Open, first, Sp, Setminus, Sp, second, Close, Sp, Cup, Sp, Open, second, Sp, Setminus, Sp, first, Close);

    private static Formula Closed { get; } =
        Seq(Open, Forall, Sp, S, Sp, InMacro, Sp, K, Comma, Sp, Forall, Sp, T, Sp, InMacro, Sp, K, Comma, Sp,
            SymmDiff(S, T), Sp, InMacro, Sp, K, Close);

    private static Formula CodeLaw { get; } = Subscript(Seq(Operatorname, Grp(F.Id("codeLaw"))), K);

    private static Formula PowK(Formula exponent) => Superscript(D(2), exponent);

    private static Formula Case(byte residue, params Formula[] claim) =>
        Seq(Open, Congruent(residue), Sp, Implies, Sp, Seq(claim), Close);

    private static Formula TwiceSize { get; } = Seq(D(2), Card(S));

    private static Formula Sign { get; } = Superscript(Seq(Open, Minus, D(1), Close), Card(S));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fair law on N >= 1 unit-quaternion cells in which no set is heavier than the empty set and "
        + "whose flip value at the set of all cells is nonnegative has rank at least "
        + "1 + 2^(N - 1) rankFactor(N); hence every feature map of a nonnegative marginal reading has at "
        + "least this dimension. With all flip values nonnegative, equality forces the uniform law on a "
        + "linear binary code with 2^k members, tight set sizes and a fixed relation between N and k.",
        H("A lower bound on the rank of a fair law and its equality case"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-rank-bound-factor"),
                DeclarationHandle.Create(Prefix + "rankFactor"),
                H("The factor of the rank bound"),
                StatementSource.FromAuthor(Disp(Seq(
                    RankFactor, Sp, Eq, Sp,
                    Begin, Grp(F.Id("cases")),
                    D(5), Sp, N, Sp, Minus, Sp, D(2), Sp, Amp, Sp, Congruent(0), Comma, RowBreak,
                    D(5), Sp, N, Sp, Minus, Sp, D(1), Sp, Amp, Sp, Congruent(1), Comma, RowBreak,
                    D(4), Sp, N, Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")),
                    End, Grp(F.Id("cases")), Comma, Quad, Sp, N, Sp, InMacro, Sp, Naturals))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a natural number N the factor is 5 N - 2 when N is divisible by 4, 5 N - 1 "
                        + "when N leaves remainder 1 on division by 4, and 4 N when it leaves remainder 2 "
                        + "or 3. The subtraction is the subtraction of natural numbers, truncated at "
                        + "zero; this matters only for N = 0, where the factor is 0. For N = 1, ..., 8 "
                        + "the factor is 4, 8, 12, 18, 24, 24, 28 and 38, and the bound "
                        + "1 + 2^(N - 1) rankFactor(N) of the theorem on the rank of a fair law below takes "
                        + "the values 5, 17, 49, 145, 385, 769, 1793 and 4865."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-rank-bound-slope"),
                DeclarationHandle.Create(Prefix + "slope"),
                H("The slope of the comparison polynomial"),
                StatementSource.FromAuthor(Disp(Seq(
                    Slope, Sp, Eq, Sp,
                    Begin, Grp(F.Id("cases")),
                    D(5), Sp, Amp, Sp, Congruent(0), Sp, Lor, Sp, Congruent(1), Comma, RowBreak,
                    D(4), Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")),
                    End, Grp(F.Id("cases")), Comma, Quad, Sp, N, Sp, InMacro, Sp, Naturals))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The slope is the integer 5 when N leaves remainder 0 or 1 on division by 4, and 4 "
                        + "when it leaves remainder 2 or 3."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-rank-bound-parity-weight"),
                DeclarationHandle.Create(Prefix + "parityWeight"),
                H("The parity weight of the comparison polynomial"),
                StatementSource.FromAuthor(Disp(Seq(
                    ParityWeight, Sp, Eq, Sp,
                    Begin, Grp(F.Id("cases")),
                    D(2), Sp, Amp, Sp, Congruent(0), Comma, RowBreak,
                    D(1), Sp, Amp, Sp, Congruent(1), Comma, RowBreak,
                    D(0), Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")),
                    End, Grp(F.Id("cases")), Comma, Quad, Sp, N, Sp, InMacro, Sp, Naturals))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The parity weight is the integer 2 when N is divisible by 4, 1 when N leaves "
                        + "remainder 1 on division by 4, and 0 otherwise. It is the coefficient of the sign "
                        + "(-1)^k in the comparison polynomial."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-rank-bound-polynomial"),
                DeclarationHandle.Create(Prefix + "dualPoly"),
                H("The comparison polynomial"),
                StatementSource.FromAuthor(Disp(Seq(
                    DualPoly(SmallK), Sp, Eq, Sp, Slope, Sp,
                    Open, D(2), Sp, SmallK, Sp, Minus, Sp, N, Close, Sp, Plus, Sp,
                    ParityWeight, Sp, Superscript(Seq(Open, Minus, D(1), Close), SmallK),
                    Comma, Quad, Sp, N, Comma, Sp, SmallK, Sp, InMacro, Sp, Naturals))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For natural numbers N and k the comparison polynomial is the integer s (2 k - N) + p "
                        + "(-1)^k with the slope s and the parity weight p of the two previous definitions. The "
                        + "bound on the rank rests on comparing 2^(N - 1) dualPoly(N, k) with the weight 4^k of "
                        + "a set of k cells."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-rank-bound-polynomial-zero"),
                DeclarationHandle.Create(Prefix + "dualPoly_zero"),
                H("The comparison polynomial at the empty set"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, AtLeastOne,
                    DualPoly(D(0)), Sp, Eq, Sp, Minus, RankFactor))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For N >= 1 the value of the comparison polynomial at k = 0 is p - s N, which is "
                        + "-rankFactor(N) in each residue class of N modulo 4. This is where the factor of the "
                        + "rank bound comes from. For N = 0 the value is 2 while rankFactor(0) = 0, because the "
                        + "subtraction in the definition of rankFactor is truncated."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-rank-bound-excess"),
                DeclarationHandle.Create(Prefix + "empty_mul_rank_eq"),
                H("The exact excess of the rank over the bound"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, AtLeastOne,
                    Forall, Sp, C, Colon, Superscript(D(2), FinN), Sp, To, Sp, Reals, Comma, Sp,
                    Operatorname, Grp(F.Id("IsFairLaw")), Open, C, Close, Sp, Implies, Esc,
                    Value(Emptyset), Sp, Rank, Sp, Eq, Sp, Value(Emptyset), Sp, Open, Bound, Close, Sp, Plus, Sp,
                    PowK(Seq(N, Sp, Minus, Sp, D(1))), Sp, ParityWeight, Sp,
                    FlipValue(FinN), Esc, Plus, Sp,
                    Subscript(Sum, Seq(S, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Lt, Sp, Value(S), Comma, Sp,
                        S, Sp, Neq, Sp, Emptyset)), Sp,
                    Open, Superscript(D(4), Card(S)), Sp, Value(Emptyset), Sp, Minus, Sp,
                    PowK(Seq(N, Sp, Minus, Sp, D(1))), Sp, DualPoly(Card(S)), Sp, Value(S), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every fair law c on N >= 1 cells, the weight of the empty set times the rank equals "
                        + "the weight of the empty set times 1 + 2^(N - 1) rankFactor(N), plus a multiple of the "
                        + "flip value at the set of all cells, plus one term for each nonempty set S of positive "
                        + "weight. Here dualPoly(N, k) = s (2 k - N) + p (-1)^k is the comparison polynomial "
                        + "with slope s and parity weight p = parityWeight(N). The identity follows by summing "
                        + "dualPoly(N, |S|) c(S) over all sets: the terms s (2 |S| - N) cancel because fairness "
                        + "gives total weight one and mean set size N/2, and the terms with (-1)^|S| add up to the "
                        + "flip value. No sign condition on the flip values is used.")),
                    Paragraph(Text(
                        "The last sum is nonnegative when no set is heavier than the empty set, because "
                        + "2^(N - 1) dualPoly(N, k) <= 4^k; the multiple of the flip value is nonnegative when "
                        + "that flip value is."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-rank-bound-law"),
                DeclarationHandle.Create(Prefix + "rank_lower_bound"),
                H("The rank of a fair law is at least 1 + 2^(N - 1) rankFactor(N)"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, AtLeastOne,
                    Forall, Sp, C, Colon, Superscript(D(2), FinN), Sp, To, Sp, Reals, Comma, Esc,
                    Operatorname, Grp(F.Id("IsFairLaw")), Open, C, Close, Sp, Land, Sp,
                    Open, Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Sp, Value(S), Sp, Le, Sp,
                    Value(Emptyset), Close, Sp, Land, Sp, D(0), Sp, Le, Sp, FlipValue(FinN), Sp, Implies, Esc,
                    Bound, Sp, Le, Sp, Rank))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A marginal reading of N unit-quaternion cells is mixture_c for a unique fair "
                        + "law c, and for nonnegative weights its least feature rank, the least dimension "
                        + "of a real Euclidean space carrying a feature map, is the rank of c: the sum of "
                        + "4^|S| over the sets S of positive weight. For a fair law on N >= 1 cells the "
                        + "rank is at least 1 + 2^(N - 1) rankFactor(N) as soon as no set carries more "
                        + "weight than the empty set and the flip value mixture_c(1, signFlip(Fin N)) at "
                        + "the set of all cells, the sum over S of c(S) (-1)^|S|, is nonnegative. Only "
                        + "these three facts are used: fairness, which gives total weight one and mean "
                        + "set size N/2; no set heavier than the empty set; and the nonnegative flip "
                        + "value at the set of all cells.")),
                    Paragraph(Text(
                        "The proof compares 4^k with 2^(N - 1) q(k), where q(k) = s (2 k - N) + "
                        + "p (-1)^k, with slope s = 5 and parity weight p = 2 or 1 when N leaves remainder "
                        + "0 or 1 on division by 4, and s = 4, p = 0 otherwise; then "
                        + "s N - p = rankFactor(N). The comparison 2^N q(k) <= 2 * 4^k holds for all k: "
                        + "q(k) <= 0 when 2 k < N, and otherwise j = 2 k - N satisfies "
                        + "s j + p (-1)^k <= 2^(j + 1). Since the ratios c(S)/c(empty set) lie between 0 "
                        + "and 1, each set of positive weight contributes at least "
                        + "(c(S)/c(empty set)) 2^(N - 1) q(|S|) to the rank, and the empty set contributes "
                        + "1, which is that amount plus 1 + 2^(N - 1) rankFactor(N). Summing with the "
                        + "weights c(S)/c(empty set), the terms s (2 |S| - N) cancel because the mean set "
                        + "size is N/2, and the terms p (-1)^|S| add up to p times the flip value at the "
                        + "set of all cells divided by c(empty set), which is nonnegative.")),
                    Paragraph(Text(
                        "The last two hypotheses cannot both be dropped; this example is checked by hand "
                        + "and not part of the formal statement. The fair law on two cells with weight 1/2 "
                        + "on each single cell has rank 4 + 4 = 8 < 17; the single cells are heavier than "
                        + "the empty set, and the flip value at the set of both cells is -1.")),
                    Paragraph(Text(
                        "The page on simplex-type codes proves that the bound is the least feature dimension "
                        + "of a nonnegative marginal reading exactly when 2^K - 3 <= N <= 2^K for some "
                        + "K >= 2; this covers N = 1, ..., 8, with the values 5, 17, 49, 145, 385, 769, 1793 "
                        + "and 4865. The next theorem shows that among the fair laws whose flip values are all "
                        + "nonnegative only uniform laws on linear binary codes can attain it. The remarks that "
                        + "follow are checked by hand and not part of the formal statement. Under the two "
                        + "hypotheses of this theorem alone other laws attain the bound: for N = 7 the fair law "
                        + "with weight 1/8 on the empty set and on each of the seven cyclic shifts of "
                        + "{1, 2, 3, 4} among the cells 1, ..., 7 satisfies both and has rank 1793, but these "
                        + "sets are not closed under symmetric difference, and one flip value of the law is "
                        + "-1/2. Since "
                        + "rankFactor(N) >= 4 N, the bound is at least 1 + N 2^(N + 1), and it is at "
                        + "least 1 + 16 C(N, 2), where C(N, 2) = N (N - 1)/2 is the number of pairs of "
                        + "cells."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-rank-bound-equality"),
                DeclarationHandle.Create(Prefix + "eq_rank_bound"),
                H("Equality in the rank bound forces a uniform law on a linear code"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, AtLeastOne,
                    Forall, Sp, C, Colon, Superscript(D(2), FinN), Sp, To, Sp, Reals, Comma, Esc,
                    Operatorname, Grp(F.Id("IsFairLaw")), Open, C, Close, Sp, Land, Sp,
                    Open, Forall, Sp, A, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Le, Sp, FlipValue(A), Close,
                    Sp, Land, Sp, Rank, Sp, Eq, Sp, Bound, Sp, Implies, Esc,
                    Exists, Sp, K, Sp, Subseteq, Sp, Superscript(D(2), FinN), Comma, Sp,
                    Exists, Sp, SmallK, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Emptyset, Sp, InMacro, Sp, K, Sp, Land, Sp, Closed, Sp, Land, Sp,
                    C, Sp, Eq, Sp, CodeLaw, Sp, Land, Sp, Card(K), Sp, Eq, Sp, PowK(SmallK), Sp, Land, Esc,
                    Open, Congruent(0), Sp, Lor, Sp, Congruent(1), Sp, Implies, Sp,
                    FlipValue(FinN), Sp, Eq, Sp, D(0), Close, Sp, Land, Esc,
                    Case(0, N, Sp, Eq, Sp, PowK(SmallK)), Sp, Land, Sp,
                    Case(1, N, Sp, Plus, Sp, D(3), Sp, Eq, Sp, PowK(Seq(SmallK, Sp, Plus, Sp, D(1)))), Sp, Land, Esc,
                    Case(2, N, Sp, Plus, Sp, D(2), Sp, Eq, Sp, PowK(Seq(SmallK, Sp, Plus, Sp, D(1)))), Sp, Land, Sp,
                    Case(3, N, Sp, Plus, Sp, D(1), Sp, Eq, Sp, PowK(SmallK)), Sp, Land, Esc,
                    Forall, Sp, S, Sp, InMacro, Sp, K, Comma, Sp, S, Sp, Neq, Sp, Emptyset, Sp, Implies, Esc,
                    Case(0, TwiceSize, Sp, Eq, Sp, N, Sp, Plus, Sp, D(1), Sp, Minus, Sp, Sign), Sp, Land, Sp,
                    Case(1, TwiceSize, Sp, Eq, Sp, N, Sp, Plus, Sp, D(2), Sp, Plus, Sp, Sign), Sp, Land, Esc,
                    Case(2, TwiceSize, Sp, Eq, Sp, N, Sp, Plus, Sp, D(2)), Sp, Land, Sp,
                    Case(3, TwiceSize, Sp, Eq, Sp, N, Sp, Plus, Sp, D(1))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let c be a fair law on N >= 1 cells whose flip values are all nonnegative and whose "
                        + "rank equals 1 + 2^(N - 1) rankFactor(N). In the proof of the bound the rank exceeds "
                        + "the bound by a sum of nonnegative gaps, one for each set, plus p times the flip "
                        + "value at the set of all cells times a positive factor, where p is the parity weight "
                        + "of the previous theorem. Equality makes every term zero. A zero gap at a nonempty "
                        + "set of positive weight forces its weight to equal the weight of the empty set and "
                        + "its size k to be one where 2^N q(k) = 2 * 4^k, so every positive weight equals the "
                        + "weight of the empty set and the set sizes are tight; and p > 0 when N leaves "
                        + "remainder 0 or 1 on division by 4, so then the flip value at the set of all cells "
                        + "vanishes. By the rigidity theorem on the page on code laws, c is then the uniform "
                        + "law on a linear code K. Its flip values are 0 and 1 and add up to 2^N c(empty set) "
                        + "= 2^N/|K|, so |K| divides 2^N and |K| = 2^k. Summing the tight sizes against the "
                        + "mean set size N/2 and the vanishing flip value gives the relation between N and k: "
                        + "N = 2^k, N + 3 = 2^(k + 1), N + 2 = 2^(k + 1) or N + 1 = 2^k when N leaves "
                        + "remainder 0, 1, 2 or 3 on division by 4. The size formulas are equations between "
                        + "integers.")),
                    Paragraph(Text(
                        "In each residue class the relation gives N = 2^K - j with K = k or K = k + 1 and j "
                        + "between 0 and 3, and N >= 1 rules out K < 2, so 2^K - 3 <= N <= 2^K for some "
                        + "K >= 2. The page on simplex-type codes carries out this step and proves that the "
                        + "bound is attained for every such N; in particular it is not attained for "
                        + "N = 9, 10, 11 or 12."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-rank-bound-dimension"),
                DeclarationHandle.Create(Prefix + "rank_lower_bound_dim"),
                H("Every feature map has dimension at least 1 + 2^(N - 1) rankFactor(N)"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, AtLeastOne,
                    Forall, Sp, Kappa, Colon, Open, Cells, Close, Sp, To, Sp, Open, Cells, Close, Sp, To, Sp,
                    Reals, Comma, Esc,
                    Operatorname, Grp(F.Id("IsMarginalReading")), Open, Kappa, Close, Sp, Land, Sp,
                    Open, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, D(0), Sp, Le, Sp, Kappa, Pair(X, Y), Close, Sp,
                    Implies, Esc,
                    Forall, Sp, R, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Forall, Sp, Varphi, Colon, Open, Cells, Close, Sp, To, Sp, Superscript(Reals, R), Comma, Esc,
                    Open, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, Kappa, Pair(X, Y), Sp, Eq, Sp,
                    Inner(Seq(Varphi, Open, X, Close), Seq(Varphi, Open, Y, Close)), Close, Sp, Implies, Sp,
                    Bound, Sp, Le, Sp, R))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Every feature map of a nonnegative marginal reading of N >= 1 unit-quaternion "
                        + "cells into a real Euclidean space has dimension at least "
                        + "1 + 2^(N - 1) rankFactor(N). The reading is mixture_c for a fair law c. Its "
                        + "flip values are its values at the configurations 1 and signFlip(A), hence "
                        + "nonnegative, so no set is heavier than the empty set by the weight bounds, and "
                        + "the flip value at the set of all cells is nonnegative. The dimension is at "
                        + "least the rank of c, which is at least the bound by the previous theorem."))),
                DescribeRole.Theorem))));
}
