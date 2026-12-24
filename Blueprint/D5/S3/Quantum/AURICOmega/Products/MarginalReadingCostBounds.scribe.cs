using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingCostBoundsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula N { get; } = F.Id("N");

    private static Formula Kk { get; } = F.Id("k");

    private static Formula Jj { get; } = F.Id("j");

    private static Formula Pp { get; } = F.Id("p");

    private static Formula S { get; } = F.Id("S");

    private static Formula A { get; } = F.Id("A");

    private static Formula C { get; } = F.Id("c");

    private static Formula CoeffA { get; } = F.Id("a");

    private static Formula CoeffB { get; } = F.Id("b");

    private static Formula Y1 { get; } = Subscript(F.Id("y"), D(1));

    private static Formula Y2 { get; } = Subscript(F.Id("y"), D(2));

    private static Formula Y3 { get; } = Subscript(F.Id("y"), D(3));

    private static Formula FinN { get; } = Seq(Op("Fin"), Sp, N);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Value(Formula set) => Seq(C, Open, set, Close);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula OfLaw(string name) => Seq(Op(name), Open, C, Close);

    private static Formula LargeCount { get; } = Card(OfLaw("largeSets"));

    private static Formula LargeMass { get; } = OfLaw("largeMass");

    private static Formula SmallMass { get; } = OfLaw("smallMass");

    private static Formula Excess { get; } = OfLaw("rankExcess");

    private static Formula RankFactor { get; } = Seq(Op("rankFactor"), Open, N, Close);

    private static Formula WindowModulus { get; } = Seq(Op("windowModulus"), Open, N, Close);

    private static Formula HalfPower { get; } = Superscript(D(2), Seq(N, Sp, Minus, Sp, D(1)));

    private static Formula Bound { get; } = Seq(D(1), Sp, Plus, Sp, HalfPower, Sp, RankFactor);

    private static Formula Rank { get; } =
        Seq(Subscript(Sum, Seq(S, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Lt, Sp, Value(S))), Sp,
            Superscript(D(4), Card(S)));

    private static Formula EveryN { get; } = Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula EveryC { get; } =
        Seq(Forall, Sp, C, Colon, Superscript(D(2), FinN), Sp, To, Sp, Reals, Comma, Sp);

    private static Formula WeightsNonneg { get; } =
        Seq(Open, Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Le, Sp, Value(S), Close);

    private static Formula FlipsNonneg { get; } =
        Seq(Open, Forall, Sp, A, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Le, Sp,
            Subscript(Op("mixture"), C), Pair(D(1), Seq(Op("signFlip"), Open, A, Close)), Close);

    private static Formula EmptyHeaviest { get; } =
        Seq(Open, Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Sp, Value(S), Sp, Le, Sp, Value(Emptyset), Close);

    private static Formula FlipAll { get; } =
        Seq(Subscript(Op("mixture"), C), Pair(D(1), Seq(Op("signFlip"), Open, FinN, Close)));

    private static Formula Fair { get; } =
        Seq(Op("IsFairLaw"), Open, C, Close, Sp, Land, Sp, EmptyHeaviest);

    private static Formula FairFlipAll { get; } =
        Seq(Fair, Sp, Land, Sp, D(0), Sp, Le, Sp, FlipAll);

    private static Formula Congruent(byte residue, byte modulus) =>
        Seq(N, Sp, Equiv, Sp, D(residue), Sp, Pmod, Grp(D(modulus)));

    private static Formula Laws(byte residue, byte modulus, Formula law) =>
        Seq(EveryN, Congruent(residue, modulus), Sp, Implies, Esc, EveryC, law, Sp, Implies, Esc);

    private static Formula CountBound(byte factor) =>
        Seq(D(factor), Sp, Open, LargeCount, Sp, Plus, Sp, D(1), Sp, Minus, Sp, WindowModulus, Close, Sp,
            Le, Sp, Excess);

    private static Formula WeightBound(Formula large, Formula small) =>
        Seq(large, Sp, Open, WindowModulus, Sp, Minus, Sp, D(1), Sp, Minus, Sp, LargeMass, Close, Sp, Plus, Sp,
            small, Sp, SmallMass, Sp, Le, Sp, Excess);

    private static Formula NextPower { get; } = Superscript(D(2), Seq(Jj, Sp, Plus, Sp, D(1)));

    private static Formula SignK { get; } = Seq(Y2, Sp, Superscript(Seq(Open, Minus, D(1), Close), Kk));

    private static Formula EverySize { get; } =
        Seq(Forall, Sp, Kk, Comma, Sp, Jj, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula Case(byte residue, Formula factor, Formula modulus) =>
        Seq(Open, Congruent(residue, 4), Sp, Implies, Sp, RankFactor, Sp, Eq, Sp, factor, Sp, Land, Sp,
            modulus, Close);

    private static Formula FiveMinus(byte value) => Seq(D(5), Sp, N, Sp, Minus, Sp, D(value));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a fair law in which no set carries more weight than the empty set, the excess of the "
        + "rank over 1 + 2^(N - 1) rankFactor(N), in units of 2^(N - 1), is bounded from below in "
        + "two ways: by a multiple of m + 1 - windowModulus(N), where m is the number of large "
        + "sets, and by a multiple of windowModulus(N) - 1 - X plus a multiple of W, where X and W "
        + "are the weights of the large and of the small sets relative to the empty set. For N "
        + "divisible by four in the second way and for odd N in the first way, the flip value at "
        + "the set of all cells is also assumed to be nonnegative.",
        H("Lower bounds for the rank by the count and the weight of the large sets"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-large-sets"),
                DeclarationHandle.Create(Prefix + "largeSets"),
                H("The large sets"),
                StatementSource.FromAuthor(Disp(Seq(
                    OfLaw("largeSets"), Sp, Eq, Sp,
                    OpenBrace, S, Sp, Subseteq, Sp, FinN, Sp, Mid, Sp, D(0), Sp, Lt, Sp, Value(S), Sp, Land, Sp,
                    N, Sp, Le, Sp, D(2), Sp, Card(S), CloseBrace))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let c assign a real weight to every set of the N cells. A set is large if its weight is "
                        + "positive and it has at least N/2 cells. For N >= 1 the empty set is not large."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-small-sets"),
                DeclarationHandle.Create(Prefix + "smallSets"),
                H("The small sets"),
                StatementSource.FromAuthor(Disp(Seq(
                    OfLaw("smallSets"), Sp, Eq, Sp,
                    OpenBrace, S, Sp, Subseteq, Sp, FinN, Sp, Mid, Sp, D(0), Sp, Lt, Sp, Value(S), Sp, Land, Sp,
                    S, Sp, Neq, Sp, Emptyset, Sp, Land, Sp, D(2), Sp, Card(S), Sp, Lt, Sp, N, CloseBrace))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A set is small if its weight is positive, it is not empty and it has fewer than N/2 cells. "
                        + "For N >= 1 every set of positive weight is empty, small or large, and only one of the "
                        + "three."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-large-mass"),
                DeclarationHandle.Create(Prefix + "largeMass"),
                H("The relative weight of the large sets"),
                StatementSource.FromAuthor(Disp(Seq(
                    LargeMass, Sp, Eq, Sp,
                    Subscript(Sum, Seq(S, Sp, InMacro, Sp, OfLaw("largeSets"))), Sp,
                    Fraction(Value(S), Value(Emptyset))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The total weight of the large sets divided by the weight of the empty set. It is written X "
                        + "below. In the formal statement a quotient with denominator zero is zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-small-mass"),
                DeclarationHandle.Create(Prefix + "smallMass"),
                H("The relative weight of the small sets"),
                StatementSource.FromAuthor(Disp(Seq(
                    SmallMass, Sp, Eq, Sp,
                    Subscript(Sum, Seq(S, Sp, InMacro, Sp, OfLaw("smallSets"))), Sp,
                    Fraction(Value(S), Value(Emptyset))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The total weight of the small sets divided by the weight of the empty set, with the same "
                        + "convention for the quotient. It is written W below."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-excess"),
                DeclarationHandle.Create(Prefix + "rankExcess"),
                H("The excess of the rank over the rank bound"),
                StatementSource.FromAuthor(Disp(Seq(
                    Excess, Sp, Eq, Sp,
                    Fraction(Seq(Rank, Sp, Minus, Sp, Open, Bound, Close), HalfPower)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The rank of c is the sum of 4^|S| over the sets S of positive weight. The excess is the real "
                        + "number by which the rank exceeds 1 + 2^(N - 1) rankFactor(N), in units of 2^(N - 1). By "
                        + "the page on the rank bound it is nonnegative for a fair law with nonnegative flip values "
                        + "on N >= 1 cells. The exponent N - 1 is a subtraction of natural numbers, so it is 0 for "
                        + "N = 0."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-rank"),
                DeclarationHandle.Create(Prefix + "rank_eq"),
                H("The rank in terms of the excess"),
                StatementSource.FromAuthor(Disp(Seq(
                    EveryN, EveryC, Esc,
                    Rank, Sp, Eq, Sp, Bound, Sp, Plus, Sp, HalfPower, Sp, Excess))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "This is the definition of the excess solved for the rank. It holds for arbitrary real "
                        + "weights and turns every lower bound for the excess into one for the rank."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-rank-iff"),
                DeclarationHandle.Create(Prefix + "add_le_mul_rank_iff"),
                H("A lower bound for the excess as an inequality of natural numbers"),
                StatementSource.FromAuthor(Disp(Seq(
                    EveryN, EveryC, Forall, Sp, CoeffA, Comma, Sp, CoeffB, Sp, InMacro, Sp, Naturals, Comma, Esc,
                    CoeffB, Sp, Open, Bound, Close, Sp, Plus, Sp, CoeffA, Sp, HalfPower, Sp, Le, Sp,
                    CoeffB, Sp, Rank, Sp, Iff, Sp, CoeffA, Sp, Le, Sp, CoeffB, Sp, Excess))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The left side compares natural numbers, the right side real numbers. For b >= 1 the "
                        + "right side says that the excess is at least a/b. The proof inserts the previous formula "
                        + "for the rank, cancels the common term and divides by 2^(N - 1) > 0. The statement holds "
                        + "for arbitrary real weights.")),
                    Paragraph(Text(
                        "The lower bound for the rank on the page on 3 * 2^p - 3 cells uses it with a = 2^p and b "
                        + "= 1. The three theorems for the residues of N on the page on the linear gap use it with "
                        + "b = 1, 6 and 72."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-small-mass-nonneg"),
                DeclarationHandle.Create(Prefix + "smallMass_nonneg"),
                H("The relative weight of the small sets is nonnegative"),
                StatementSource.FromAuthor(Disp(Seq(
                    EveryN, EveryC, D(0), Sp, Le, Sp, Value(Emptyset), Sp, Implies, Sp, D(0), Sp, Le, Sp, SmallMass))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Small sets have positive weight, so every term of the sum is a quotient of a positive "
                        + "number and a nonnegative number.")),
                    Paragraph(Text(
                        "The hypothesis is needed; the example is checked by exact rational arithmetic outside "
                        + "Lean and not part of the formal statement. For N = 3, weight -1 on the empty set and "
                        + "weight 1 on {1} give W = -1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-large-mass-card"),
                DeclarationHandle.Create(Prefix + "largeMass_le_card"),
                H("The relative weight of the large sets is at most their number"),
                StatementSource.FromAuthor(Disp(Seq(
                    EveryN, EveryC, EmptyHeaviest, Sp, Implies, Sp, LargeMass, Sp, Le, Sp, LargeCount))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A large set has positive weight and is not heavier than the empty set. So every term of "
                        + "X is at most 1, and there are as many terms as large sets. By the page on weight bounds "
                        + "the hypothesis holds when all flip values are nonnegative.")),
                    Paragraph(Text(
                        "The hypothesis is needed; the example is checked by exact rational arithmetic outside "
                        + "Lean and not part of the formal statement. For N = 1, weight 1 on the empty set and "
                        + "weight 2 on {1} give one large set and X = 2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-large-mass-cap"),
                DeclarationHandle.Create(Prefix + "largeMass_le"),
                H("Few large sets carry little more weight than a power of two minus one"),
                StatementSource.FromAuthor(Disp(Seq(
                    EveryN, EveryC, WeightsNonneg, Sp, Land, Sp, FlipsNonneg, Sp, Implies, Esc,
                    Forall, Sp, Pp, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    LargeCount, Sp, Plus, Sp, D(1), Sp, Lt, Sp, D(2), Sp, Cdot, Sp, Superscript(D(2), Pp), Sp,
                    Implies, Esc,
                    LargeMass, Sp, Le, Sp, Superscript(D(2), Pp), Sp, Minus, Sp, D(1), Sp, Plus, Sp,
                    Fraction(Superscript(D(2), Pp), Seq(D(2), Sp, Cdot, Sp, Superscript(D(2), Pp), Sp, Minus, Sp,
                        D(1), Sp, Minus, Sp, LargeCount)), Sp, SmallMass))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the weights and all flip values be nonnegative. For N >= 1 this is the bound of the "
                        + "page on the mass bound, applied to the family of the large sets. The empty set is not in "
                        + "this family, and the nonempty sets of positive weight outside it are the small sets. For "
                        + "N = 0 there is at most one large set and no small set, and the claim follows from the "
                        + "previous theorem. The bound says that X can exceed 2^p - 1 only if the small sets carry "
                        + "weight, as long as there are fewer than 2^(p + 1) - 1 large sets.")),
                    Paragraph(Text(
                        "The examples that follow are checked by exact rational arithmetic outside Lean and not "
                        + "part of the formal statement. The number of large sets cannot be allowed to reach 2^(p + "
                        + "1) - 1. For N = 2 the law with weight 1/4 on each of the four sets has three large sets, "
                        + "X = 3 and W = 0, and for p = 1 the right side is 1. The condition on the flip values is "
                        + "needed. For N = 4 take weight 1/10 on the empty set and on the set of all cells, and "
                        + "weight 2/5 on {1, 2} and on {3, 4}. There are three large sets, X = 9 and W = 0, and the "
                        + "flip value at {1, 3} is -3/5. For p = 2 the right side is 3.")),
                    Paragraph(Text(
                        "The proof uses that the weights are nonnegative when it averages over families of sets. "
                        + "Whether the inequality holds without this condition is not decided here."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-certificate"),
                DeclarationHandle.Create(Prefix + "le_rankExcess"),
                H("Five coefficients that satisfy a condition for every size bound the excess"),
                StatementSource.FromAuthor(Disp(Seq(
                    EveryN, D(1), Sp, Le, Sp, N, Sp, Implies, Sp, EveryC, Fair, Sp, Implies, Esc,
                    Forall, Sp, Y1, Comma, Sp, Y2, Comma, Sp, Y3, Comma, Sp, CoeffA, Comma, Sp, CoeffB, Sp,
                    InMacro, Sp, Reals, Comma, Sp, D(0), Sp, Le, Sp, Y2, Sp, FlipAll, Sp, Land, Esc,
                    Open, EverySize, Kk, Sp, Le, Sp, N, Sp, Land, Sp, D(2), Sp, Kk, Sp, Eq, Sp, N, Sp, Plus, Sp, Jj,
                    Sp, Implies, Sp, Y3, Sp, Le, Sp, NextPower, Sp, Land, Sp,
                    Y3, Sp, Plus, Sp, Open, Y1, Sp, Jj, Sp, Plus, Sp, SignK, Sp, Minus, Sp, CoeffA, Close, Sp,
                    Le, Sp, NextPower, Close, Sp, Land, Esc,
                    Open, EverySize, D(1), Sp, Le, Sp, Kk, Sp, Land, Sp, D(2), Sp, Kk, Sp, Plus, Sp, Jj, Sp, Eq, Sp,
                    N, Sp, Land, Sp, D(0), Sp, Lt, Sp, Jj, Sp, Implies, Sp,
                    Minus, Y1, Sp, Jj, Sp, Plus, Sp, SignK, Sp, Plus, Sp, CoeffB, Sp, Le, Sp,
                    Fraction(D(2), Superscript(D(2), Jj)), Close, Sp, Implies, Esc,
                    Y3, Sp, LargeCount, Sp, Plus, Sp, Y1, Sp, N, Sp, Minus, Sp, Y2, Sp, Minus, Sp,
                    CoeffA, Sp, LargeMass, Sp, Plus, Sp, CoeffB, Sp, SmallMass, Sp, Minus, Sp, RankFactor, Sp,
                    Le, Sp, Excess))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let c be a fair law on N >= 1 cells in which no set carries more weight than the empty "
                        + "set. This holds when all flip values are nonnegative. In units of 2^(N - 1), a set S "
                        + "contributes 4^|S| = 2^(e + 1) to the rank, where e = 2 |S| - N. The first condition "
                        + "concerns the sizes k <= N with e = j >= 0, the second one the sizes k >= 1 with e = -j < "
                        + "0. If both hold and y2 times the flip value at the set of all cells is nonnegative, the "
                        + "excess is at least y3 m + y1 N - y2 - a X + b W - rankFactor(N), where m is the number "
                        + "of large sets.")),
                    Paragraph(Text(
                        "The proof compares both sides set by set. Put x = c(S)/c(empty set), so that 0 < x <= 1 "
                        + "for every set of positive weight. For a large set the first condition gives 2^(e + 1) >= "
                        + "y3 + x (y1 e + y2 (-1)^|S| - a), because the right side is linear in x and the condition "
                        + "is this inequality at x = 0 and x = 1. For a small set the second condition, multiplied "
                        + "by x <= 1, gives 2^(e + 1) >= x (y1 e + y2 (-1)^|S| + b). These inequalities are summed "
                        + "over all sets.")),
                    Paragraph(Text(
                        "Two facts evaluate the sums. Fairness gives total weight one and mean set size N/2, so "
                        + "the sum of x (2 |S| - N) over all sets is zero, and over the nonempty sets it is N. The "
                        + "flip value at the set of all cells is the sum of c(S) (-1)^|S|. So y2 times the sum of x "
                        + "(-1)^|S| over the nonempty sets is at least -y2. For y2 = 0 the condition on the flip "
                        + "value is empty.")),
                    Paragraph(Text(
                        "The hypotheses are needed; the examples are checked by exact rational arithmetic outside "
                        + "Lean and not part of the formal statement. For N = 0 the weight 1 on the empty set has "
                        + "excess 0, but y3 = 2 with the other coefficients zero satisfies both conditions and "
                        + "would give 2. For N = 1 the weight 1 on the empty set is not fair and has excess -4, but "
                        + "y1 = 3, y3 = 1 and zeros would give -1. For N = 2 the law with weight 1/2 on {1} and on "
                        + "{2} is fair, but its sets are heavier than the empty set. Its excess is -9/2, and y1 = "
                        + "3, y3 = 2 and zeros would give 2. For N = 2 the law with weight 1/2 on the empty set and "
                        + "on {1, 2} has excess 0 and flip value 1 at {1, 2}. The coefficients y1 = 4, y2 = -1, y3 "
                        + "= 2, a = 1 and b = 0 satisfy both conditions, but y2 times the flip value is negative, "
                        + "and they would give 2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-power"),
                DeclarationHandle.Create(Prefix + "twelve_mul_add_four_le"),
                H("A linear function below a power of two"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Jj, Sp, InMacro, Sp, Naturals, Comma, Sp, D(5), Sp, Le, Sp, Jj, Sp, Implies, Sp,
                    D(1, 2), Sp, Jj, Sp, Plus, Sp, D(4), Sp, Le, Sp, NextPower))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "By induction on j, starting from equality at j = 5, where both sides are 64. For j = 4 the "
                        + "inequality fails, since 52 > 32. In the applications this settles the first condition of "
                        + "the general bound above for all j >= 5 at once, because every choice of coefficients below "
                        + "has y1 <= 12. Only finitely many j remain."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-residues"),
                DeclarationHandle.Create(Prefix + "rankFactor_windowModulus_cast"),
                H("The factor and the window modulus by the residue of N"),
                StatementSource.FromAuthor(Disp(Seq(
                    EveryN, D(1), Sp, Le, Sp, N, Sp, Implies, Esc,
                    Case(0, FiveMinus(2), Seq(WindowModulus, Sp, Eq, Sp, N)), Sp, Land, Esc,
                    Case(1, FiveMinus(1), Seq(D(2), Sp, WindowModulus, Sp, Eq, Sp, N, Sp, Plus, Sp, D(3))), Sp,
                    Land, Esc,
                    Case(2, Seq(D(4), Sp, N), Seq(D(2), Sp, WindowModulus, Sp, Eq, Sp, N, Sp, Plus, Sp, D(2))), Sp,
                    Land, Esc,
                    Case(3, Seq(D(4), Sp, N), Seq(WindowModulus, Sp, Eq, Sp, N, Sp, Plus, Sp, D(1)))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The definitions of rankFactor on the page on the rank bound and of windowModulus on the page "
                        + "on the mass bound use subtraction and division of natural numbers. For N >= 1 the formulas "
                        + "hold as equations between real numbers. For N = 0 the first formula fails, because "
                        + "rankFactor(0) = 0 and not -2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-count-even"),
                DeclarationHandle.Create(Prefix + "count_bound_even"),
                H("The count bound for even N"),
                StatementSource.FromAuthor(Disp(Seq(
                    EveryN, D(1), Sp, Le, Sp, N, Sp, Land, Sp, Congruent(0, 2), Sp, Implies, Esc,
                    EveryC, Fair, Sp, Implies, Esc, CountBound(2)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For even N >= 1 the excess is at least 2 (m + 1 - windowModulus(N)), where m is the "
                        + "number of large sets. So a law with windowModulus(N) or more large sets has a rank above "
                        + "the rank bound. The proof takes y1 = 3, y3 = 2 and the other coefficients zero in the "
                        + "general bound, so no flip value is needed. The first condition is 3 j + 2 <= 2^(j + 1) "
                        + "for even j, with equality at j = 0 and j = 2. The second one holds because its left side "
                        + "is negative. The bound is 2 m + 3 N - rankFactor(N), and the formulas for the two "
                        + "residues give the claim.")),
                    Paragraph(Text(
                        "The hypotheses are needed; the examples are checked by exact rational arithmetic outside "
                        + "Lean and not part of the formal statement. For N = 0 the weight 1 on the empty set has m "
                        + "= 1 and excess 0, and the left side is 4. For N = 2 the weight 1 on the empty set is not "
                        + "fair and has excess -8, and the left side is -2. For N = 2 the fair law with weight 1/2 "
                        + "on {1} and on {2} has sets heavier than the empty set and excess -9/2, and the left side "
                        + "is 2. For odd N the inequality can fail. For N = 5 take weight 1/6 on the empty set and "
                        + "on the five sets of three cyclically consecutive cells. This law is fair, no set is "
                        + "heavier than the empty set, and the flip value at the set of all cells is -2/3. It has m "
                        + "= 5 and excess -4, and the left side is 4."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-count-odd"),
                DeclarationHandle.Create(Prefix + "count_bound_odd"),
                H("The count bound for odd N"),
                StatementSource.FromAuthor(Disp(Seq(
                    Laws(1, 2, FairFlipAll), CountBound(4)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For odd N the factor is 4 instead of 2, and the flip value at the set of all cells is "
                        + "assumed to be nonnegative. For N = 1 mod 4 the proof takes y1 = y2 = 3, y3 = 4 and a = b "
                        + "= 0. The residue fixes the sign: a set with e = 1 has odd size and a set with e = 3 has "
                        + "even size, and the first condition is an equality at both. For N = 3 mod 4 the proof "
                        + "takes y3 = 4 and the other coefficients zero, since a set with more than N/2 cells "
                        + "contributes at least 4. In this case it does not use the flip value.")),
                    Paragraph(Text(
                        "The hypotheses are needed; the examples are checked by exact rational arithmetic outside "
                        + "Lean and not part of the formal statement. For N = 2 the law with weight 1/4 on each of "
                        + "the four sets has m = 3 and excess 4, and 4 (3 + 1 - 2) = 8. For N = 5 the weight 1 on "
                        + "the empty set is not fair and has excess -24, and the left side is -12. For N = 5 the "
                        + "fair law with weight 1/2 on {1, 2, 3} and on {4, 5} has flip value 0 at the set of all "
                        + "cells, but its sets are heavier than the empty set. It has m = 1 and excess -305/16, and "
                        + "the left side is -8. The condition on the flip value cannot be dropped either. For N = 5 "
                        + "take weight 1/6 on the empty set and on the five sets of three cyclically consecutive "
                        + "cells. This law is fair, no set is heavier than the empty set, and the flip value at the "
                        + "set of all cells is -2/3. It has m = 5 and excess -4, and the left side is 8."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-weight-zero"),
                DeclarationHandle.Create(Prefix + "weight_bound_zero"),
                H("The weight bound for N divisible by four"),
                StatementSource.FromAuthor(Disp(Seq(
                    Laws(0, 4, FairFlipAll),
                    WeightBound(Fraction(D(5), D(2)), D(2, 0))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For N divisible by 4 the excess is at least (5/2) (windowModulus(N) - 1 - X) + 20 W, if "
                        + "the flip value at the set of all cells is nonnegative. This is useful when the large "
                        + "sets carry less than windowModulus(N) - 1 times the weight of the empty set. For N >= 1 "
                        + "the proof takes y1 = 15/2, y2 = 9/2, y3 = 0, a = 5/2 and b = 20 in the general bound. "
                        + "The sign (-1)^|S| is 1 for e divisible by 4 and -1 for the other even e. The first "
                        + "condition is an equality at e = 0, 2 and 4, the second one at e = -2. For N = 0 there "
                        + "are no small sets, X is nonnegative and the excess is at least -1, so the claim is "
                        + "immediate.")),
                    Paragraph(Text(
                        "The hypotheses are needed; the examples are checked by exact rational arithmetic outside "
                        + "Lean and not part of the formal statement. For N = 4 the weight 1 on the empty set is "
                        + "not fair and has excess -18, and the left side is 15/2. For N = 4 the fair law with "
                        + "weight 1/2 on {1, 2} and on {3, 4} has flip value 1 at the set of all cells and excess "
                        + "-113/8. Its empty set has weight zero, so X = W = 0 and the left side is 15/2. For N = 3 "
                        + "the law with weight 1/8 on each of the eight sets has X = 4, W = 3 and excess 19, and "
                        + "the left side is 115/2. The condition on the flip value cannot be dropped. For N = 8 "
                        + "take weight 1/6 on the empty set, on {1, 2, 3, 4} and on the complements of {1, 2, 5}, "
                        + "{3, 4, 6}, {1, 3, 7} and {2, 4, 8}. This law is fair, no set is heavier than the empty "
                        + "set, and the flip value at the set of all cells is -1/3. It has X = 5, W = 0 and excess "
                        + "-4, and the left side is 5."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-weight-odd"),
                DeclarationHandle.Create(Prefix + "weight_bound_odd"),
                H("The weight bound for odd N"),
                StatementSource.FromAuthor(Disp(Seq(
                    Laws(1, 2, Fair), WeightBound(D(2), D(7))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For odd N the excess is at least 2 (windowModulus(N) - 1 - X) + 7 W. The proof takes y1 "
                        + "= 6, y2 = y3 = 0, a = 2 and b = 7, so no flip value is needed. The first condition is 6 "
                        + "j - 2 <= 2^(j + 1) for odd j, with equality at j = 1 and j = 3, and the second one is an "
                        + "equality at j = 1.")),
                    Paragraph(Text(
                        "The hypotheses are needed; the examples are checked by exact rational arithmetic outside "
                        + "Lean and not part of the formal statement. For N = 1 the weight 1 on the empty set is "
                        + "not fair and has excess -4, and the left side is 2. For N = 5 the fair law with weight "
                        + "1/2 on {1, 2, 3} and on {4, 5} has sets heavier than the empty set and excess -305/16. "
                        + "Its empty set has weight zero, so X = W = 0 and the left side is 6. For even N the "
                        + "inequality can fail. For N = 8 take weight 1/6 on the empty set, on {1, 2, 3, 4} and on "
                        + "the complements of {1, 2, 5}, {3, 4, 6}, {1, 3, 7} and {2, 4, 8}. This law is fair, no "
                        + "set is heavier than the empty set, and the flip value at the set of all cells is -1/3. "
                        + "It has X = 5, W = 0 and excess -4, and the left side is 4."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-cost-bounds-weight-two"),
                DeclarationHandle.Create(Prefix + "weight_bound_two"),
                H("The weight bound for N = 2 mod 4"),
                StatementSource.FromAuthor(Disp(Seq(
                    Laws(2, 4, Fair),
                    WeightBound(D(1, 6), Fraction(D(4, 9), D(2)))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For N = 2 mod 4 the excess is at least 16 (windowModulus(N) - 1 - X) + (49/2) W. The "
                        + "proof takes y1 = 12, y2 = y3 = 0, a = 16 and b = 49/2, so no flip value is needed. The "
                        + "first condition is 12 j - 16 <= 2^(j + 1) for even j, with equality at j = 2 and j = 4, "
                        + "and the second one is an equality at j = 2.")),
                    Paragraph(Text(
                        "The hypotheses are needed; the examples are checked by exact rational arithmetic outside "
                        + "Lean and not part of the formal statement. For N = 2 the weight 1 on the empty set is "
                        + "not fair and has excess -8, and the left side is 16. For N = 2 the fair law with weight "
                        + "1/2 on {1} and on {2} has sets heavier than the empty set and excess -9/2. Its empty set "
                        + "has weight zero, so X = 0 and the left side is 16. For N = 4 the law with weight 1/2 on "
                        + "the empty set and on the set of all cells has X = 1, W = 0 and excess 14, and the left "
                        + "side is 32.")),
                    Paragraph(Text(
                        "The count bounds and the weight bounds work together. If there are many large sets, the "
                        + "count bound applies. If there are few, X is small by the two bounds for X above, unless "
                        + "the small sets carry weight, and the weight bound applies in both cases. The page on the "
                        + "linear gap and the page on 3 * 2^p - 3 cells carry this out."))),
                DescribeRole.Theorem))));
}
