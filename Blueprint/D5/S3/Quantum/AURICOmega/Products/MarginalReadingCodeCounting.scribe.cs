using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingCodeCountingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula N { get; } = F.Id("N");

    private static Formula Kk { get; } = F.Id("k");

    private static Formula K { get; } = F.Id("K");

    private static Formula Family { get; } = F.Id("F");

    private static Formula S { get; } = F.Id("S");

    private static Formula T { get; } = F.Id("T");

    private static Formula A { get; } = F.Id("A");

    private static Formula C { get; } = F.Id("c");

    private static Formula U { get; } = F.Id("u");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula FinN { get; } = Seq(Op("Fin"), Sp, N);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Value(Formula set) => Seq(C, Open, set, Close);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula OddCard(Formula set) => Seq(Op("Odd"), Open, Card(set), Close);

    private static Formula SymmDiff(Formula first, Formula second) =>
        Seq(Open, first, Sp, Setminus, Sp, second, Close, Sp, Cup, Sp, Open, second, Sp, Setminus, Sp, first, Close);

    private static Formula ClosedFamilies { get; } =
        Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp,
            Forall, Sp, K, Sp, Subseteq, Sp, Superscript(D(2), FinN), Comma, Esc,
            Open, Forall, Sp, S, Sp, InMacro, Sp, K, Comma, Sp, Forall, Sp, T, Sp, InMacro, Sp, K, Comma, Sp,
            SymmDiff(S, T), Sp, InMacro, Sp, K, Close, Sp, Implies, Esc);

    private static Formula Members(Formula condition) =>
        Seq(OpenBrace, S, Sp, InMacro, Sp, K, Sp, Mid, Sp, condition, CloseBrace);

    private static Formula EvenMembers { get; } =
        Members(Seq(Op("Even"), Open, Card(S), Close));

    private static Formula SomeMember(Formula condition) =>
        Seq(Exists, Sp, S, Sp, InMacro, Sp, K, Comma, Sp, condition);

    private static Formula Meet { get; } =
        Seq(OpenBrace, Cell, Sp, InMacro, Sp, S, Sp, Mid, Sp, Cell, Sp, InMacro, Sp, A, CloseBrace);

    private static Formula Cases(Formula value, Formula condition, Formula other) =>
        Seq(Begin, Grp(F.Id("cases")),
            value, Sp, Amp, Sp, condition, Comma, RowBreak,
            other, Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")),
            End, Grp(F.Id("cases")));

    private static Formula Congruent(byte residue) => Seq(N, Sp, Equiv, Sp, D(residue), Sp, Pmod, Grp(D(4)));

    private static Formula Sign { get; } = Superscript(Seq(Open, Minus, D(1), Close), Kk);

    private static Formula Weight(Formula size) => Seq(Op("dualWeight"), Open, N, Comma, size, Close);

    private static Formula PowFour(Formula exponent) => Superscript(D(4), exponent);

    private static Formula HalfPower { get; } = Superscript(D(2), Seq(N, Sp, Minus, Sp, D(1)));

    private static Formula Half { get; } = Seq(Lfloor, Sp, N, Slash, D(2), Rfloor);

    private static Formula GapPower { get; } = PowFour(Seq(Half, Sp, Plus, Sp, D(1)));

    private static Formula Sizes { get; } =
        Seq(Forall, Sp, N, Comma, Sp, Kk, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula AtLeastOne { get; } = Seq(D(1), Sp, Le, Sp, N);

    private static Formula Bound { get; } =
        Seq(D(1), Sp, Plus, Sp, HalfPower, Sp, Op("rankFactor"), Open, N, Close);

    private static Formula Rank { get; } =
        Seq(Subscript(Sum, Seq(S, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Lt, Sp, Value(S))), Sp,
            PowFour(Card(S)));

    private static Formula FlipAll { get; } =
        Seq(Subscript(Op("mixture"), C), Open, D(1), Comma, Op("signFlip"), Open, FinN, Close, Close);

    private static Formula Excess { get; } =
        Seq(Open, PowFour(Card(S)), Sp, Value(Emptyset), Sp, Minus, Sp, Weight(Card(S)), Sp, Value(S), Close);

    private static Formula BudgetFor(Formula laws) =>
        Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp, AtLeastOne, Sp, Implies, Esc,
            Forall, Sp, C, Colon, Superscript(D(2), FinN), Sp, To, Sp, Reals, Comma, Sp,
            Op("IsFairLaw"), Open, C, Close, Sp, Land, Sp,
            Open, Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Sp, Value(S), Sp, Le, Sp, Value(Emptyset), Close,
            laws, Sp, Implies, Esc,
            Forall, Sp, Beta, Sp, InMacro, Sp, Naturals, Comma, Sp,
            Rank, Sp, Le, Sp, Bound, Sp, Plus, Sp, Beta, Sp, Implies, Esc);

    private static Formula Budget { get; } =
        BudgetFor(Seq(Sp, Land, Sp, D(0), Sp, Le, Sp, FlipAll));

    private static Formula NonemptyPositive { get; } =
        Seq(D(0), Sp, Lt, Sp, Value(S), Sp, Land, Sp, S, Sp, Neq, Sp, Emptyset);

    private static Formula ForallFamilies { get; } =
        Seq(Forall, Sp, Family, Sp, Subseteq, Sp, Superscript(D(2), FinN), Comma, Sp);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a family of sets of cells closed under symmetric difference each covered cell lies in exactly half "
        + "of the members, no or half of the members have odd size, and a nonempty one has a power of two "
        + "members. If the rank of a fair law with nonnegative flip values exceeds the rank bound by at most "
        + "beta, the excesses 4^|S| c(empty set) - dualWeight(N, |S|) c(S) of the nonempty sets of positive "
        + "weight sum to at most beta c(empty set).",
        H("Counting in linear codes and a budget for the excess of the rank"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-odd-meet"),
                DeclarationHandle.Create(Prefix + "two_mul_card_odd_inter"),
                H("No member or exactly half of the members meet a set in an odd number of cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    ClosedFamilies, Forall, Sp, A, Sp, Subseteq, Sp, FinN, Comma, Sp,
                    D(2), Card(Members(OddCard(Meet))), Sp, Eq, Sp,
                    Cases(Card(K), SomeMember(OddCard(Meet)), D(0))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let K be a family of sets of N cells closed under symmetric difference and let A be any "
                        + "set of cells. If some member S_0 meets A in an odd number of cells, taking the "
                        + "symmetric difference with S_0 is an involution of K that exchanges the members meeting A "
                        + "in an odd number of cells with those meeting it in an even number, so each kind makes "
                        + "up half of K.")),
                    Paragraph(Text(
                        "Closure is needed; this example is checked by hand and not part of the formal statement. "
                        + "In the family of the sets empty, {0} and {1} on two cells exactly one of the three "
                        + "members meets {0} in an odd number of cells."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-cell"),
                DeclarationHandle.Create(Prefix + "two_mul_card_mem"),
                H("A covered cell lies in exactly half of the members"),
                StatementSource.FromAuthor(Disp(Seq(
                    ClosedFamilies, Forall, Sp, Cell, Sp, InMacro, Sp, FinN, Comma, Sp,
                    D(2), Card(Members(Seq(Cell, Sp, InMacro, Sp, S))), Sp, Eq, Sp,
                    Cases(Card(K), SomeMember(Seq(Cell, Sp, InMacro, Sp, S)), D(0))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "This is the previous theorem for A = {a}: a cell lies in no member of K or in exactly "
                        + "half of the members."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-sum"),
                DeclarationHandle.Create(Prefix + "two_mul_sum_card"),
                H("The sum of the sizes of the members"),
                StatementSource.FromAuthor(Disp(Seq(
                    ClosedFamilies,
                    D(2), Sp, Subscript(Sum, Seq(S, Sp, InMacro, Sp, K)), Sp, Card(S), Sp, Eq, Sp,
                    Card(K), Sp, Cdot, Sp,
                    Card(Seq(OpenBrace, Cell, Sp, InMacro, Sp, FinN, Sp, Mid, Sp,
                        SomeMember(Seq(Cell, Sp, InMacro, Sp, S)), CloseBrace))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Counting the pairs of a cell and a member containing it cell by cell, twice the sum of "
                        + "the sizes is |K| times the number of cells that lie in some member. If K covers all N "
                        + "cells, the mean size of a member is N/2. For example, with the cells of N = 9 numbered "
                        + "from 1, the family of the sets empty, {1, ..., 6}, {4, ..., 9} and {1, 2, 3, 7, 8, 9} is "
                        + "closed and covers every cell, and 2 (0 + 6 + 6 + 6) = 36 = 4 * 9."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-odd"),
                DeclarationHandle.Create(Prefix + "two_mul_card_odd"),
                H("No member or exactly half of the members have odd size"),
                StatementSource.FromAuthor(Disp(Seq(
                    ClosedFamilies,
                    D(2), Card(Members(OddCard(S))), Sp, Eq, Sp,
                    Cases(Card(K), SomeMember(OddCard(S)), D(0))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "This is the first theorem for A the set of all cells. Equivalently, all members or exactly "
                        + "half of the members have even size."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-even-members"),
                DeclarationHandle.Create(Prefix + "symmDiff_mem_filter_even"),
                H("The members of even size form a closed family"),
                StatementSource.FromAuthor(Disp(Seq(
                    ClosedFamilies,
                    Forall, Sp, S, Comma, Sp, T, Sp, InMacro, Sp, EvenMembers, Comma, Sp,
                    SymmDiff(S, T), Sp, InMacro, Sp, EvenMembers))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "If K is closed under symmetric difference, so is the family of its members of even "
                        + "size, because |S| + |T| and the size of the symmetric difference of S and T differ "
                        + "by twice the number of common cells."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-power"),
                DeclarationHandle.Create(Prefix + "exists_card_eq_two_pow"),
                H("The number of members is a power of two"),
                StatementSource.FromAuthor(Disp(Seq(
                    ClosedFamilies, K, Sp, Neq, Sp, Emptyset, Sp, Implies, Sp,
                    Exists, Sp, Kk, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Card(K), Sp, Eq, Sp, Superscript(D(2), Kk)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Go through the cells one at a time and keep only the members that miss the cell. The "
                        + "remaining family stays closed, and by the count for a single cell each step keeps all "
                        + "members or exactly half of them. After the last cell only the empty set is left, so |K| "
                        + "is a power of two. The family with no members is closed as well, so K has to be "
                        + "nonempty."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-weight"),
                DeclarationHandle.Create(Prefix + "dualWeight"),
                H("The comparison weight of a set size"),
                StatementSource.FromAuthor(Disp(Seq(
                    Weight(Kk), Sp, Eq, Sp, HalfPower, Sp, Op("dualPoly"), Open, N, Comma, Kk, Close, Comma, Esc,
                    Op("dualPoly"), Open, N, Comma, Kk, Close, Sp, Eq, Sp,
                    Begin, Grp(F.Id("cases")),
                    D(5), Open, D(2), Kk, Sp, Minus, Sp, N, Close, Sp, Plus, Sp, D(2), Sp, Sign, Sp, Amp, Sp,
                    Congruent(0), Comma, RowBreak,
                    D(5), Open, D(2), Kk, Sp, Minus, Sp, N, Close, Sp, Plus, Sp, Sign, Sp, Amp, Sp,
                    Congruent(1), Comma, RowBreak,
                    D(4), Open, D(2), Kk, Sp, Minus, Sp, N, Close, Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")),
                    End, Grp(F.Id("cases")),
                    Comma, Quad, Sp, N, Comma, Sp, Kk, Sp, InMacro, Sp, Naturals))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "An integer attached to the size k of a set of N cells: 2^(N - 1) times the comparison "
                        + "polynomial dualPoly(N, k) = slope(N) (2 k - N) + parityWeight(N) (-1)^k of the module on "
                        + "the rank bound, with slope 5 and parity weight 2 or 1 when N leaves remainder 0 or 1 on "
                        + "division by 4, and slope 4 and parity weight 0 otherwise. The exponent N - 1 is the "
                        + "subtraction of natural numbers, truncated at zero, so the factor is 1 for N = 0. "
                        + "At k = 0 and N >= 1 it is "
                        + "-2^(N - 1) rankFactor(N). For N = 9 it is 2^8 (5 (2 k - 9) + (-1)^k): it takes the "
                        + "values -11264, -1024, 1024, 4096 and 6144 at k = 0, 4, 5, 6 and 7, to be compared with "
                        + "4^k = 1, 256, 1024, 4096 and 16384."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-weight-zero"),
                DeclarationHandle.Create(Prefix + "dualWeight_zero"),
                H("The comparison weight of the empty set"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp, AtLeastOne, Sp, Implies, Sp,
                    Weight(D(0)), Sp, Eq, Sp, Minus, HalfPower, Sp, Op("rankFactor"), Open, N, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At size zero the comparison weight is 2^(N - 1) times dualPoly(N, 0) = "
                        + "-rankFactor(N). For N = 0 the weight is 2 while rankFactor(0) = 0, so N >= 1 is "
                        + "needed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-weight-le"),
                DeclarationHandle.Create(Prefix + "dualWeight_le"),
                H("The comparison weight is at most 4^k"),
                StatementSource.FromAuthor(Disp(Seq(
                    Sizes, AtLeastOne, Sp, Implies, Sp, Weight(Kk), Sp, Le, Sp, PowFour(Kk)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For N >= 1 the comparison weight is negative for 2 k < N. For 2 k = N + j with j >= 0, "
                        + "4^k = 2^(N - 1) 2^(j + 1), and 2^(j + 1) is compared with s j + p (-1)^k, where s is the "
                        + "slope and p the parity weight, directly for j < 4 and by induction for larger j. The "
                        + "case N = 0 is excluded: there the weight at k = 0 is 2 > 1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-tight"),
                DeclarationHandle.Create(Prefix + "dualWeight_eq_iff"),
                H("The tight sizes"),
                StatementSource.FromAuthor(Disp(Seq(
                    Sizes, AtLeastOne, Sp, Implies, Esc,
                    Open, Weight(Kk), Sp, Eq, Sp, PowFour(Kk), Sp, Iff, Sp,
                    Kk, Sp, Eq, Sp, Half, Sp, Plus, Sp, D(1), Sp, Lor, Sp,
                    Open, Congruent(0), Sp, Land, Sp, Kk, Sp, Eq, Sp, Half, Close, Sp, Lor, Sp,
                    Open, Congruent(1), Sp, Land, Sp, Kk, Sp, Eq, Sp, Half, Sp, Plus, Sp, D(2), Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "These are the only sizes at which the comparison is an equality: floor(N/2) + 1 for every "
                        + "N >= 1, also N/2 for N = 0 mod 4, and also floor(N/2) + 2 for N = 1 mod 4. For N = 9 "
                        + "they are 5 and 6."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-gap-above"),
                DeclarationHandle.Create(Prefix + "dualWeight_add_le"),
                H("The gap at the other sizes above N/2"),
                StatementSource.FromAuthor(Disp(Seq(
                    Sizes, AtLeastOne, Sp, Land, Sp, N, Sp, Lt, Sp, D(2), Kk, Sp, Land, Sp,
                    Weight(Kk), Sp, Neq, Sp, PowFour(Kk), Sp, Implies, Sp,
                    Weight(Kk), Sp, Plus, Sp, GapPower, Sp, Le, Sp, PowFour(Kk)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At a size k > N/2 that is not tight, 4^k exceeds the comparison weight by at least "
                        + "4^(floor(N/2) + 1). The restriction to k > N/2 is needed: for N = 2 and k = 1 the "
                        + "comparison weight is 0, and the gap is 4 instead of 16."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-below"),
                DeclarationHandle.Create(Prefix + "dualWeight_le_neg"),
                H("The comparison weight below N/2"),
                StatementSource.FromAuthor(Disp(Seq(
                    Sizes, D(2), Kk, Sp, Lt, Sp, N, Sp, Implies, Sp,
                    Weight(Kk), Sp, Le, Sp, Minus, GapPower))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At a size k < N/2 the comparison weight is at most -4^(floor(N/2) + 1). For N = 9 and "
                        + "k = 4 both sides are -1024."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-above"),
                DeclarationHandle.Create(Prefix + "dualWeight_nonneg"),
                H("The comparison weight above N/2 is nonnegative"),
                StatementSource.FromAuthor(Disp(Seq(
                    Sizes, N, Sp, Lt, Sp, D(2), Kk, Sp, Implies, Sp, D(0), Sp, Le, Sp, Weight(Kk)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For 2 k > N the slope term is at least 4 and the parity term at least -2, so the "
                        + "comparison weight is nonnegative; here N = 0 is allowed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-excess"),
                DeclarationHandle.Create(Prefix + "excess_nonneg"),
                H("The excess of a set of cells is nonnegative"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp, AtLeastOne, Sp, Implies, Esc,
                    Forall, Sp, C, Colon, Superscript(D(2), FinN), Sp, To, Sp, Reals, Comma, Sp,
                    Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Sp,
                    D(0), Sp, Le, Sp, Value(S), Sp, Land, Sp, Value(S), Sp, Le, Sp, Value(Emptyset), Sp, Implies, Sp,
                    D(0), Sp, Le, Sp, Excess))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The excess of a set S is 4^|S| c(empty set) - dualWeight(N, |S|) c(S). It is nonnegative "
                        + "when the weight of S lies between zero and the weight of the empty set, since "
                        + "dualWeight(N, k) <= 4^k. If c(empty set) > 0 and c(S) > 0, it is zero only when the "
                        + "size of S is tight and c(S) = c(empty set).")),
                    Paragraph(Text(
                        "The excesses are the terms of an exact identity proved in the module on the rank bound as "
                        + "empty_mul_rank_eq. For every fair law c on N >= 1 cells, the weight of the empty set "
                        + "times the rank of c equals the weight of the empty set times "
                        + "1 + 2^(N - 1) rankFactor(N), plus 2^(N - 1) parityWeight(N) times the flip value at the "
                        + "set of all cells, plus the sum of the excesses of the nonempty sets of positive weight. "
                        + "No sign condition on the flip values is needed for the identity.")),
                    Paragraph(Text(
                        "An example for N = 9, checked by hand and not part of the formal statement: for the "
                        + "uniform law on the four sets empty, {1, ..., 6}, {4, ..., 9} and {1, 2, 3, 7, 8, 9} the "
                        + "rank is 12289, all excesses vanish because 6 is a tight size and all four weights are "
                        + "1/4, and the flip value is 1 because all sizes are even. After multiplication by 4 the "
                        + "identity reads 12289 = 11265 + 4 * 256."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-parity-budget"),
                DeclarationHandle.Create(Prefix + "parity_add_sum_excess_le"),
                H("The parity term and the excesses share one budget"),
                StatementSource.FromAuthor(Disp(Seq(
                    BudgetFor(Seq()), ForallFamilies,
                    Open, Forall, Sp, S, Sp, InMacro, Sp, Family, Comma, Sp, NonemptyPositive, Close, Sp,
                    Implies, Esc,
                    HalfPower, Sp, Op("parityWeight"), Open, N, Close, Sp, FlipAll, Sp, Plus, Sp,
                    Subscript(Sum, Seq(S, Sp, InMacro, Sp, Family)), Sp, Excess, Sp, Le, Sp,
                    Beta, Sp, Value(Emptyset)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let c be a fair law on N >= 1 cells in which no set is heavier than the empty set "
                        + "and whose rank is at most 1 + 2^(N - 1) rankFactor(N) + beta. For any family F of "
                        + "nonempty sets of positive weight, the parity term 2^(N - 1) parityWeight(N) times "
                        + "the flip value at the set of all cells, plus the excesses of the members of F, is at "
                        + "most beta times the weight of the empty set. If F contains all such sets, the "
                        + "identity above says that the left side is c(empty set) times the difference of the "
                        + "rank and the bound; the excesses of the sets left out are nonnegative. The flip "
                        + "value may be negative here."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-budget"),
                DeclarationHandle.Create(Prefix + "sum_excess_le"),
                H("The total excess is bounded by the excess of the rank"),
                StatementSource.FromAuthor(Disp(Seq(
                    Budget, ForallFamilies,
                    Open, Forall, Sp, S, Sp, InMacro, Sp, Family, Comma, Sp, NonemptyPositive, Close, Sp,
                    Implies, Sp, Subscript(Sum, Seq(S, Sp, InMacro, Sp, Family)), Sp, Excess, Sp, Le, Sp,
                    Beta, Sp, Value(Emptyset)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let c be a fair law on N >= 1 cells in which no set is heavier than the empty set and "
                        + "whose flip value at the set of all cells is nonnegative; both conditions hold when all "
                        + "flip values are nonnegative. If the rank is at most 1 + 2^(N - 1) rankFactor(N) + beta, "
                        + "the excesses of any family F of nonempty sets of positive weight sum to at most beta "
                        + "times the weight of the empty set. The condition on the flip value makes the parity "
                        + "term of the previous theorem nonnegative, so it can be dropped."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-set-budget"),
                DeclarationHandle.Create(Prefix + "excess_le"),
                H("The excess of one set is bounded by the excess of the rank"),
                StatementSource.FromAuthor(Disp(Seq(
                    Budget, Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Sp, NonemptyPositive, Sp, Implies, Sp,
                    Excess, Sp, Le, Sp, Beta, Sp, Value(Emptyset)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "This is the previous theorem for a family with a single member S."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-exclusion-above"),
                DeclarationHandle.Create(Prefix + "four_pow_sub_dualWeight_le"),
                H("Exclusion of sizes with nonnegative comparison weight"),
                StatementSource.FromAuthor(Disp(Seq(
                    Budget, Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Sp, NonemptyPositive, Sp, Land, Sp,
                    D(0), Sp, Le, Sp, Weight(Card(S)), Sp, Implies, Sp,
                    PowFour(Card(S)), Sp, Minus, Sp, Weight(Card(S)), Sp, Le, Sp, Beta))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a law as in the previous theorem, a nonempty set S of positive weight whose "
                        + "comparison weight is nonnegative satisfies 4^|S| - dualWeight(N, |S|) <= beta, because "
                        + "c(S) <= c(empty set) and c(empty set) > 0. With beta < 4^(floor(N/2) + 1) the gap above "
                        + "leaves only tight sizes among the sets of positive weight with more than N/2 cells."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-counting-exclusion-below"),
                DeclarationHandle.Create(Prefix + "four_pow_add_min_le"),
                H("Exclusion of sizes with nonpositive comparison weight"),
                StatementSource.FromAuthor(Disp(Seq(
                    Budget, Forall, Sp, U, Sp, InMacro, Sp, Naturals, Comma, Sp, ForallFamilies,
                    Open, Forall, Sp, T, Sp, InMacro, Sp, Family, Comma, Sp, D(0), Sp, Lt, Sp, Value(T), Sp, Land, Sp,
                    Weight(Card(T)), Sp, Eq, Sp, PowFour(Card(T)), Sp, Land, Sp,
                    U, Sp, Le, Sp, PowFour(Card(T)), Close, Sp, Implies, Esc,
                    Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Sp, NonemptyPositive, Sp, Land, Sp,
                    Weight(Card(S)), Sp, Le, Sp, D(0), Sp, Land, Sp,
                    Value(Emptyset), Sp, Minus, Sp, Value(S), Sp, Le, Sp,
                    Subscript(Sum, Seq(T, Sp, InMacro, Sp, Family)), Sp,
                    Open, Value(Emptyset), Sp, Minus, Sp, Value(T), Close, Sp, Implies, Esc,
                    PowFour(Card(S)), Sp, Plus, Sp,
                    Min, Open, Minus, Weight(Card(S)), Comma, Sp, U, Close, Sp, Le, Sp, Beta))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For the same laws let F be a family of sets of positive weight whose sizes are tight, "
                        + "each with 4^|T| >= u. Let S be a nonempty set of positive weight whose comparison "
                        + "weight is at most zero and whose deficit c(empty set) - c(S) is at most the total "
                        + "deficit of F. Then 4^|S| + min(-dualWeight(N, |S|), u) <= beta.")),
                    Paragraph(Text(
                        "With m the minimum, the excess of S is at least 4^|S| c(empty set) + m c(S), and the "
                        + "excesses of the members of F, which are 4^|T| times their deficits, sum to at least "
                        + "m (c(empty set) - c(S)). Together they are at least (4^|S| + m) c(empty set), and the "
                        + "bound on the total excess applies to F with S added. By the page on deficits the "
                        + "condition on the deficit holds for every S in the code span of F when all flip values "
                        + "are nonnegative; with u = 4^(floor(N/2) + 1) > beta this excludes nonempty sets of "
                        + "positive weight in the code span with fewer than N/2 cells. The empty set is not "
                        + "excluded."))),
                DescribeRole.Theorem))));
}
