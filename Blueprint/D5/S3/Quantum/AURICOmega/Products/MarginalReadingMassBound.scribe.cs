using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingMassBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound.";

    private static readonly LibraryNoteRef TuranOnGroups =
        LibraryNoteRef.Create("D5/L/Fourier/kolountzakisrevesz2006turan");

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula N { get; } = F.Id("N");

    private static Formula Kk { get; } = F.Id("k");

    private static Formula P { get; } = F.Id("p");

    private static Formula B { get; } = F.Id("B");

    private static Formula K { get; } = F.Id("K");

    private static Formula L { get; } = F.Id("L");

    private static Formula S { get; } = F.Id("S");

    private static Formula T { get; } = F.Id("T");

    private static Formula A { get; } = F.Id("A");

    private static Formula C { get; } = F.Id("c");

    private static Formula FinN { get; } = Seq(Op("Fin"), Sp, N);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Modulus { get; } = Seq(Op("windowModulus"), Open, N, Close);

    private static Formula Congruent(byte residue) => Seq(N, Sp, Equiv, Sp, D(residue), Sp, Pmod, Grp(D(4)));

    private static Formula PowTwo(Formula exponent) => Superscript(D(2), exponent);

    private static Formula Value(Formula set) => Seq(C, Open, set, Close);

    private static Formula Relative(Formula set) => Fraction(Value(set), Value(Emptyset));

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula CellsN { get; } = Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula Weights { get; } =
        Seq(Forall, Sp, C, Colon, PowTwo(FinN), Sp, To, Sp, Reals, Comma, Esc);

    private static Formula ForallFamily(Formula family) =>
        Seq(Forall, Sp, family, Sp, Subseteq, Sp, PowTwo(FinN), Comma, Sp);

    private static Formula WeightsNonneg { get; } =
        Seq(Open, Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Le, Sp, Value(S), Close);

    private static Formula FlipsNonneg { get; } =
        Seq(Open, Forall, Sp, A, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Le, Sp,
            Subscript(Op("mixture"), C), Pair(D(1), Seq(Op("signFlip"), Open, A, Close)), Close);

    private static Formula SymmDiff(Formula first, Formula second) =>
        Seq(Open, first, Sp, Setminus, Sp, second, Close, Sp, Cup, Sp, Open, second, Sp, Setminus, Sp, first, Close);

    private static Formula Closed(Formula family) =>
        Seq(Open, Forall, Sp, S, Sp, InMacro, Sp, family, Comma, Sp, Forall, Sp, T, Sp, InMacro, Sp, family,
            Comma, Sp, SymmDiff(S, T), Sp, InMacro, Sp, family, Close);

    private static Formula Outside(Formula set, Formula family) =>
        Seq(Neg, Sp, Open, set, Sp, InMacro, Sp, family, Close);

    private static Formula Over(Formula family) => Subscript(Sum, Seq(S, Sp, InMacro, Sp, family));

    private static Formula OverOthers { get; } =
        Subscript(Sum, Seq(S, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Lt, Sp, Value(S), Comma, Sp,
            S, Sp, Neq, Sp, Emptyset, Comma, Sp, Outside(S, B)));

    private static Formula FewSets { get; } =
        Seq(Outside(Emptyset, B), Sp, Land, Sp,
            Card(B), Sp, Plus, Sp, D(1), Sp, Lt, Sp, D(2), Sp, Cdot, Sp, PowTwo(P));

    private static Formula Coefficient { get; } =
        Fraction(PowTwo(P), Seq(D(2), Sp, Cdot, Sp, PowTwo(P), Sp, Minus, Sp, D(1), Sp, Minus, Sp, Card(B)));

    private static Formula ForallP { get; } = Seq(Forall, Sp, P, Sp, InMacro, Sp, Naturals, Comma, Esc);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The windows 2^k - 3 <= N <= 2^k with k >= 2 are the N for which one number computed from N is a "
        + "power of two. For weights with nonnegative flip values the mean over a family closed under "
        + "symmetric difference does not increase when the family grows. If the weights are nonnegative too, a "
        + "family of nonempty sets with fewer than 2^(p + 1) - 1 members has weight at most (2^p - 1) c(empty "
        + "set) plus a multiple of the weight of the other nonempty sets.",
        H("The windows as powers of two, and a bound on the weight of few sets"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-mass-bound-window-modulus"),
                DeclarationHandle.Create(Prefix + "windowModulus"),
                H("The number that decides the windows"),
                StatementSource.FromAuthor(Disp(Seq(
                    Modulus, Sp, Eq, Sp,
                    Begin, Grp(F.Id("cases")),
                    N, Sp, Amp, Sp, Congruent(0), Comma, RowBreak,
                    Open, N, Sp, Plus, Sp, D(3), Close, Slash, D(2), Sp, Amp, Sp, Congruent(1), Comma, RowBreak,
                    Open, N, Sp, Plus, Sp, D(2), Close, Slash, D(2), Sp, Amp, Sp, Congruent(2), Comma, RowBreak,
                    N, Sp, Plus, Sp, D(1), Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")),
                    End, Grp(F.Id("cases")), Comma, Quad, Sp, N, Sp, InMacro, Sp, Naturals))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a natural number N this natural number is N, (N + 3)/2, (N + 2)/2 or N + 1 when "
                        + "N leaves remainder 0, 1, 2 or 3 on division by 4. Both divisions by 2 are exact. "
                        + "For N = 0, ..., 12 the values are 0, 2, 2, 4, 4, 4, 4, 8, 8, 6, 6, 12 and 12."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-mass-bound-windows"),
                DeclarationHandle.Create(Prefix + "windowModulus_eq_two_pow_iff"),
                H("The windows are the numbers with a power of two"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN,
                    Open, Exists, Sp, Kk, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Modulus, Sp, Eq, Sp, PowTwo(Kk), Close, Sp, Iff, Esc,
                    Open, Exists, Sp, Kk, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    D(2), Sp, Le, Sp, Kk, Sp, Land, Sp, PowTwo(Kk), Sp, Le, Sp, N, Sp, Plus, Sp, D(3), Sp, Land, Sp,
                    N, Sp, Le, Sp, PowTwo(Kk), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A window is the set of the four numbers N with 2^k - 3 <= N <= 2^k, for some k >= "
                        + "2. By the page on simplex-type codes the windows contain exactly the N >= 1 for "
                        + "which the rank bound 1 + 2^(N - 1) rankFactor(N) is attained. The theorem says that "
                        + "N lies in a window exactly when windowModulus(N) is a power of two. The powers of "
                        + "two include 2^0 = 1. No hypothesis on N is needed: for N = 0 the number is 0 and N "
                        + "lies in no window.")),
                    Paragraph(Text(
                        "For k >= 2 the number 2^k is divisible by 4, so the window of k contains one number "
                        + "of each residue. These are N = 2^k and N = 2^k - 1, where the number is 2^k, and N "
                        + "= 2^k - 2 and N = 2^k - 3, where it is 2^(k - 1). Conversely, if the number is 2^j, "
                        + "solving for N in each residue class gives N = 2^j, 2^(j + 1) - 3, 2^(j + 1) - 2 or "
                        + "2^j - 1, and the residue of N forces the exponent of the window to be at least 2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-mass-bound-means"),
                DeclarationHandle.Create(Prefix + "card_mul_sum_le"),
                H("Means do not increase when a closed family grows"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, Weights,
                    FlipsNonneg, Sp, Implies, Esc,
                    ForallFamily(K), ForallFamily(L),
                    Closed(K), Sp, Land, Sp, Closed(L), Sp, Land, Sp, K, Sp, Subseteq, Sp, L, Sp, Implies, Esc,
                    Card(K), Sp, Over(L), Sp, Value(S), Sp, Le, Sp, Card(L), Sp, Over(K), Sp, Value(S)))),
                AssessedProvenance.FromRepo(TuranOnGroups),
                Blocks(
                    Paragraph(Text(
                        "Let c be real weights on the sets of N cells whose flip values mixture_c(1, "
                        + "signFlip(A)), the sums over S of c(S) (-1)^|S cap A|, are all nonnegative. Let K be "
                        + "contained in L, both closed under symmetric difference. Then |K| times the weight "
                        + "of L is at most |L| times the weight of K. For K nonempty this says that the mean "
                        + "of c over L is at most its mean over K; for K empty both sides are zero. The "
                        + "weights may be negative and their total is not restricted. For K = {empty set} and "
                        + "L = {empty set, S} the inequality is c(S) <= c(empty set), the first bound of the "
                        + "page on the weight bounds.")),
                    Paragraph(Text(
                        "By inversion 2^N c(S) is the sum over A of (-1)^|S cap A| times the flip value at "
                        + "A. Summed over the members S of K, the signs give |K| when every member of K meets "
                        + "A in an even number of cells and 0 otherwise, by the signed sum on the page on code "
                        + "laws. So 2^N times the weight of K is |K| times the sum of the flip values at these "
                        + "A. This is Poisson summation for the group of the sets of cells under symmetric "
                        + "difference. A set A that is counted for L is also counted for K, and the flip "
                        + "values are nonnegative.")),
                    Paragraph(Text(
                        "For nonempty K this is a known fact. Weights with nonnegative flip values are the "
                        + "real positive definite functions on the group of the sets of cells. Kolountzakis "
                        + "and Revesz show that the sums of a positive definite function over the cosets of a "
                        + "subgroup form a positive definite function on the quotient group. Its largest value "
                        + "is the value at the coset K, which is the weight of K. Adding this up over the "
                        + "|L|/|K| cosets of K in L gives the inequality. When c vanishes on K outside the "
                        + "empty set and L is the family of all sets, it is their packing bound for the "
                        + "subgroup K: the total weight is at most (2^N / |K|) c(empty set).")),
                    Paragraph(Text(
                        "Every hypothesis is needed; these examples are checked by hand and not part of the "
                        + "formal statement. Flip values: on one cell the weights 0 on the empty set and 1 on "
                        + "{0} have flip value -1 at {0}, and the mean is 0 over {empty set} but 1/2 over both "
                        + "sets. Closure of K: on one cell the weights 1 on the empty set and 0 on {0} have "
                        + "flip values 1, and the mean is 0 over K = {{0}} but 1/2 over both sets. For the "
                        + "last two examples take two cells and weight 1 on the empty set and on {1}, weight 0 "
                        + "on {0} and {0, 1}; the flip values are 2, 2, 0, 0. The closed family K = {empty "
                        + "set, {0}} has mean 1/2. The family {empty set, {0}, {1}} contains K, is not closed "
                        + "and has mean 2/3. The family {empty set, {1}} is closed, does not contain K and has "
                        + "mean 1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-mass-bound-few-sets"),
                DeclarationHandle.Create(Prefix + "sum_le_of_card_lt"),
                H("The weight of few nonempty sets"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, Weights,
                    WeightsNonneg, Sp, Land, Sp, FlipsNonneg, Sp, Implies, Esc,
                    ForallFamily(B), ForallP,
                    FewSets, Sp, Implies, Esc,
                    Over(B), Sp, Value(S), Sp, Le, Sp,
                    Open, PowTwo(P), Sp, Minus, Sp, D(1), Close, Sp, Value(Emptyset), Sp, Plus, Sp,
                    Coefficient, Sp, OverOthers, Sp, Value(S)))),
                AssessedProvenance.FromRepo(TuranOnGroups),
                Blocks(
                    Paragraph(Text(
                        "Let c be nonnegative weights on the sets of N cells with nonnegative flip values. "
                        + "Let B be a family of nonempty sets and p a natural number with |B| + 1 < 2 * 2^p. "
                        + "Write W for the total weight of the other nonempty sets of positive weight. Then "
                        + "the weight of B is at most (2^p - 1) c(empty set) + 2^p W / (2 * 2^p - 1 - |B|). "
                        + "The members of B may have weight zero, and the total weight need not be one. Since "
                        + "no set is heavier than the empty set, |B| c(empty set) is always a bound; the "
                        + "theorem improves it when |B| is at least 2^p and W is small.")),
                    Paragraph(Text(
                        "The proof finds a family closed under symmetric difference that contains the empty "
                        + "set, contains no member of B and has little weight. Start with K = {empty set}. Let "
                        + "K have these properties and (|B| + 1) |K| < 2^N. A set T outside K such that no "
                        + "symmetric difference of T with a member of K lies in B gives a family with the same "
                        + "properties and twice as many members: K together with these symmetric differences. "
                        + "There are at least 2^N - (|B| + 1) |K| such T. The added weight, summed over all of "
                        + "them, is at most |K| W, because for each member of K the new sets are distinct, "
                        + "nonempty and outside B. So some T adds at most |K| W / (2^N - (|B| + 1) |K|).")),
                    Paragraph(Text(
                        "For N > p the doubling reaches 2^(N - p - 1) members with weight at most c(empty "
                        + "set) + W/2^p. One more doubling adds at most W/(2 * 2^p - 1 - |B|) and gives 2^(N - "
                        + "p) members. By the theorem on means the total weight of all 2^N sets is at most 2^p "
                        + "times the weight of this family. Subtracting c(empty set) and W gives the claim. "
                        + "For N <= p the total weight is at most 2^N c(empty set), which suffices.")),
                    Paragraph(Text(
                        "The first term cannot be lowered for any p. This and the other examples are checked "
                        + "by hand and not part of the formal statement. For N = p cells, weight 1 on every "
                        + "set and B the family of all nonempty sets, there are no other sets and both sides "
                        + "are 2^p - 1. For N = p + 1 and the same choice of c and B, |B| + 1 equals 2 * 2^p, "
                        + "W is 0, and the weight 2 * 2^p - 1 of B exceeds 2^p - 1, so the condition on |B| "
                        + "cannot be relaxed to allow equality.")),
                    Paragraph(Text(
                        "Nonnegative flip values are needed: on one cell the weights 0 on the empty set and "
                        + "1 on {0} violate the bound for B = {{0}} and p = 1. The empty set has to stay out "
                        + "of B: on one cell with weight 1 on both sets, B = {empty set, {0}} has weight 2 "
                        + "while the bound for p = 1 is 1. Nonnegative weights are used in the averaging step. "
                        + "Whether the bound also holds for weights of both signs is not settled here.")),
                    Paragraph(Text(
                        "The case W = 0, where the other nonempty sets carry no weight, follows from known "
                        + "results. The total weight is then c(empty set) plus the weight of B, and the claim "
                        + "is that it is at most 2^p c(empty set). Let K be closed under symmetric difference "
                        + "with 2^(N - p) members, among them the empty set and no member of B. Then c "
                        + "vanishes on K outside the empty set, and the packing bound of Kolountzakis and "
                        + "Revesz for the subgroup K gives this claim. The counting argument above supplies "
                        + "such a K for N > p; for N <= p the bound c(S) <= c(empty set) suffices.")),
                    Paragraph(Text(
                        "For W > 0 the packing bound does not apply to K, since c may be positive on K "
                        + "outside the empty set. The proof uses the inequality of means instead and chooses K "
                        + "by averaging so that this weight is small. A bound with the term in W was not found "
                        + "in the literature searched; the search was limited."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-mass-bound-relative"),
                DeclarationHandle.Create(Prefix + "sum_div_le_of_card_lt"),
                H("The same bound relative to the empty set"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, Weights,
                    WeightsNonneg, Sp, Land, Sp, FlipsNonneg, Sp, Implies, Esc,
                    ForallFamily(B), ForallP,
                    FewSets, Sp, Implies, Esc,
                    Over(B), Sp, Relative(S), Sp, Le, Sp,
                    PowTwo(P), Sp, Minus, Sp, D(1), Sp, Plus, Sp,
                    Coefficient, Sp, OverOthers, Sp, Relative(S)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Under the hypotheses of the previous theorem the same bound holds for the relative "
                        + "weights c(S)/c(empty set). If c(empty set) is positive, this is the previous bound "
                        + "divided by c(empty set). If c(empty set) is zero, all relative weights are zero by "
                        + "the convention for division by zero, and the right side is 2^p - 1, which is "
                        + "nonnegative. The page on cost bounds applies the bound to the sets of positive "
                        + "weight with at least N/2 cells.")),
                    Paragraph(Text(
                        "The conditions on B, on |B| and on the flip values are needed; the examples are "
                        + "checked by hand and not part of the formal statement. With weight 1 on every set the "
                        + "relative weights equal the weights. So the two examples above, B = {empty set, {0}} "
                        + "for one cell and p = 1, and B the family of all nonempty sets for N = p + 1 cells, "
                        + "violate the relative bound as well. For the flip values take one cell with weight 1 "
                        + "on the empty set and 2 on {0}. The flip value at {0} is -1. For B = {{0}} and p = 1 "
                        + "the left side is 2 and the right side is 1. Whether the bound also holds for weights "
                        + "of both signs is not settled here."))),
                DescribeRole.Theorem))));
}
