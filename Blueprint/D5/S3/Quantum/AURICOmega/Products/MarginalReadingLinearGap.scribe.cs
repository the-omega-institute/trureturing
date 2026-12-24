using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingLinearGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Inner(Formula left, Formula right) => Seq(Langle, Sp, left, Comma, Sp, right, Sp, Rangle);

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Unit { get; } = Seq(Op("unitary"), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula Kk { get; } = F.Id("k");

    private static Formula Dist { get; } = F.Id("d");

    private static Formula S { get; } = F.Id("S");

    private static Formula A { get; } = F.Id("A");

    private static Formula C { get; } = F.Id("c");

    private static Formula R { get; } = F.Id("r");

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula FinN { get; } = Seq(Op("Fin"), Sp, N);

    private static Formula Cells { get; } = Seq(FinN, Sp, To, Sp, Unit);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula HalfPower { get; } = Superscript(D(2), Seq(N, Sp, Minus, Sp, D(1)));

    private static Formula Bound { get; } =
        Seq(D(1), Sp, Plus, Sp, HalfPower, Sp, Op("rankFactor"), Open, N, Close);

    private static Formula Positive { get; } =
        Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp, D(1), Sp, Le, Sp, N);

    private static Formula Every { get; } =
        Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula Congruent(byte residue, byte modulus) =>
        Seq(N, Sp, Equiv, Sp, D(residue), Sp, Pmod, Grp(D(modulus)));

    private static Formula Admissible { get; } =
        Seq(Forall, Sp, Dist, Sp, InMacro, Sp, Naturals, Comma, Sp,
            Open, Forall, Sp, Kk, Sp, InMacro, Sp, Naturals, Comma, Sp, Dist, Sp, Le, Sp,
            Lvert, Sp, Op("windowModulus"), Open, N, Close, Sp, Minus, Sp, Superscript(D(2), Kk), Sp, Rvert,
            Close, Sp, Implies, Esc);

    private static Formula FlipsNonneg { get; } =
        Seq(Open, Forall, Sp, A, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Le, Sp,
            Subscript(Op("mixture"), C), Pair(D(1), Seq(Op("signFlip"), Open, A, Close)), Close);

    private static Formula Laws { get; } =
        Seq(Forall, Sp, C, Colon, Superscript(D(2), FinN), Sp, To, Sp, Reals, Comma, Sp,
            Op("IsFairLaw"), Open, C, Close, Sp, Land, Sp, FlipsNonneg, Sp, Implies, Esc);

    private static Formula Rank { get; } =
        Seq(Subscript(Sum, Seq(S, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Lt, Sp, C, Open, S, Close)), Sp,
            Superscript(D(4), Seq(Lvert, Sp, S, Sp, Rvert)));

    private static Formula ScaledBound(Formula scale, Formula factor) =>
        Seq(scale, Sp, Open, Bound, Close, Sp, Plus, Sp, factor, Sp, Dist, Sp, Cdot, Sp, HalfPower);

    private static Formula Features { get; } =
        Seq(Forall, Sp, Kappa, Colon, Open, Cells, Close, Sp, To, Sp, Open, Cells, Close, Sp, To, Sp,
            Reals, Comma, Esc,
            Op("IsMarginalReading"), Open, Kappa, Close, Sp, Land, Sp,
            Open, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, D(0), Sp, Le, Sp, Kappa, Pair(X, Y), Close, Sp,
            Implies, Esc,
            Forall, Sp, R, Sp, InMacro, Sp, Naturals, Comma, Sp,
            Forall, Sp, Varphi, Colon, Open, Cells, Close, Sp, To, Sp, Superscript(Reals, R), Comma, Esc,
            Open, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, Kappa, Pair(X, Y), Sp, Eq, Sp,
            Inner(Seq(Varphi, Open, X, Close), Seq(Varphi, Open, Y, Close)), Close, Sp, Implies, Sp);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Let d be at most the distance from windowModulus(N) to every power of two. For N >= 1 cells, a fair "
        + "law with nonnegative flip values has rank at least 1 + 2^(N - 1) rankFactor(N) + K d 2^(N - 1), "
        + "where K is 1 for N = 0 mod 4, 7/6 for odd N and 49/72 for N = 2 mod 4. The same bounds hold for the "
        + "dimension of every feature map of a nonnegative marginal reading.",
        H("The gap above the rank bound grows linearly with the distance from the windows"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-linear-gap-mod-zero"),
                DeclarationHandle.Create(Prefix + "rank_add_mul_le_of_mod_zero"),
                H("The linear gap for N = 0 mod 4"),
                StatementSource.FromAuthor(Disp(Seq(
                    Positive, Sp, Land, Sp, Congruent(0, 4), Sp, Implies, Sp, Admissible, Laws,
                    Bound, Sp, Plus, Sp, Dist, Sp, Cdot, Sp, HalfPower, Sp, Le, Sp, Rank))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The number windowModulus(N) is defined on the page on the mass bound. It is N, (N + 3)/2, "
                        + "(N + 2)/2 or N + 1 for N = 0, 1, 2, 3 mod 4. The number rankFactor(N) is defined on the "
                        + "page on the rank bound. The rank of c is the sum of 4^|S| over the sets S of positive "
                        + "weight.")),
                    Paragraph(Text(
                        "The hypothesis on d says that d is at most the distance from windowModulus(N) to every "
                        + "power of two. So the largest admissible d is the distance from windowModulus(N) to the "
                        + "nearest power of two. By the page on the mass bound, windowModulus(N) is a power of two "
                        + "exactly when 2^k - 3 <= N <= 2^k for some k >= 2. In these windows d = 0 is the only "
                        + "admissible value, and the theorem gives the rank bound 1 + 2^(N - 1) rankFactor(N) "
                        + "itself. For all other N the value d = 1 is admissible, and the theorem gives a larger "
                        + "bound. For N = 0 mod 4, windowModulus(N) is N.")),
                    Paragraph(Text(
                        "The proof works with the excess E, which is the rank minus the rank bound, divided by "
                        + "2^(N - 1). A set of positive weight is large if it has at least N/2 cells, and small if "
                        + "it is nonempty and has fewer. Let m be the number of large sets, and let X and W be the "
                        + "total weights of the large and of the small sets, divided by c(empty set). Write M for "
                        + "windowModulus(N). The page on the cost bounds gives the count bound E >= b1 (m + 1 - M) "
                        + "and the weight bound E >= b (M - 1 - X) + g W. The numbers (b1, b, g) are (2, 5/2, 20) "
                        + "for N = 0 mod 4, (4, 2, 7) for odd N and (2, 16, 49/2) for N = 2 mod 4. They need a fair "
                        + "law in which no set is heavier than the empty set. The count bound for odd N and the "
                        + "weight bound for N = 0 mod 4 also need a nonnegative flip value at the set of all cells. "
                        + "The same page gives X <= m, and X <= P - 1 + P W / (2 P - 1 - m) for every power of two "
                        + "P with m + 1 < 2 P. Only this last bound uses the flip values at all sets. By an "
                        + "equivalence on the same page, an excess of at least K d is the same as the stated "
                        + "inequality for the rank.")),
                    Paragraph(Text(
                        "For d = 0 the claim E >= 0 is the rank bound. Let d >= 1, let P be the largest power of "
                        + "two with P <= M, and put D = M - P and a = m + 1 - P. The hypothesis on d, used only "
                        + "for P and 2 P, gives d <= D and d <= P - D. If a <= 0, then X <= P - 1 and the weight "
                        + "bound gives E >= b D. If a >= P, the count bound gives E >= b1 (P - D). Now let "
                        + "0 < a < P. The weight bound, together with X <= m and the bound on X by W, gives "
                        + "E >= b D or E >= b (D - a) + g a (P - a)/P.")),
                    Paragraph(Text(
                        "Three ranges remain in the second case. For a <= D the last lower bound is at least a "
                        + "weighted mean of b D and g D (P - D)/P, and D (P - D)/P >= d/2. For a > D and "
                        + "2 a <= P + D, multiply this lower bound by b1 and the count bound E >= b1 (a - D) by b, "
                        + "and add. The terms with a - D cancel, and a (P - a)/P >= d/4, so "
                        + "(b + b1) E >= b1 g d/4. For 2 a > P + D the count bound alone gives E >= b1 d/2. Hence "
                        + "E >= K d for every K >= 0 with 2 K <= b1, K <= b, 2 K <= g and 4 K (b + b1) <= b1 g. "
                        + "The numbers 1, 7/6 and 49/72 are the largest K that these four inequalities allow for "
                        + "the three triples above. The theorems do not say that they are best possible.")),
                    Paragraph(Text(
                        "The gap has no upper limit. This remark is checked by hand and not part of the formal "
                        + "statement. Let N = 3 * 2^p with p >= 2. Then N = 0 mod 4 and windowModulus(N) = N. The "
                        + "powers of two next to N are 2^(p + 1) and 2^(p + 2), both at distance 2^p, so d = 2^p is "
                        + "admissible. The rank exceeds the rank bound by at least 2^p * 2^(N - 1), that is by "
                        + "N/3 units of size 2^(N - 1).")),
                    Paragraph(Text(
                        "The page on the gap outside the windows adds 4^(floor(N/2) + 1) instead, which is 8 units "
                        + "of size 2^(N - 1) for even N and 4 units for odd N. Neither result implies the other. "
                        + "The following comparison, with d the distance to the nearest power of two and N outside "
                        + "the windows, is checked by hand and not part of the formal statement. For N = 0 mod 4 "
                        + "the new term is larger when d >= 12, first at N = 44. It is equal when d = 8, as for "
                        + "N = 24, and smaller when d = 4, the only other value. For N = 1 mod 4 it is larger when "
                        + "d >= 4, first at N = 21, and smaller when d = 2, as for N = 9. For N = 2 mod 4 it is "
                        + "larger when d >= 12, first at N = 86, and smaller otherwise. For N = 3 mod 4 it is "
                        + "always larger, because d is then a positive multiple of 4.")),
                    Paragraph(Text(
                        "The hypotheses are needed; except where a page is named, these examples are checked by "
                        + "hand and not part of the formal statement. For N = 0 the weight 0 on the empty set is a "
                        + "fair law, since the conditions on the cells are empty. Its rank is 0, while the claimed "
                        + "bound is at least 1. For N = 4 the page on simplex-type codes gives a law whose rank "
                        + "equals the rank bound, so d = 1 fails there. For N = 12 the largest admissible d is 4 "
                        + "and the claimed bound is 118785 + 8192 = 126977. The law with weight 1/2 on "
                        + "{1, ..., 6} and on {7, ..., 12} is fair and has rank 2 * 4^6 = 8192, but its flip value "
                        + "at {1, 7} is -1. The weight 1 on the empty set has all flip values 1 and rank 1, but it "
                        + "is not fair for N >= 1. The condition N = 0 mod 4 selects the triple (b1, b, g) in the "
                        + "proof. For odd N the next theorem gives more. For N = 2 mod 4 this proof gives only the "
                        + "factor 49/72; whether the factor 1 holds there is not decided here."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-linear-gap-odd"),
                DeclarationHandle.Create(Prefix + "rank_add_mul_le_of_odd"),
                H("The linear gap for odd N"),
                StatementSource.FromAuthor(Disp(Seq(
                    Every, Congruent(1, 2), Sp, Implies, Sp, Admissible, Laws,
                    ScaledBound(D(6), D(7)), Sp, Le, Sp, D(6), Sp, Rank))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For odd N the rank exceeds the rank bound by at least (7/6) d 2^(N - 1). The statement is "
                        + "multiplied by 6 so that it is an inequality of natural numbers. The number "
                        + "windowModulus(N) is (N + 3)/2 for N = 1 mod 4 and N + 1 for N = 3 mod 4. The proof is "
                        + "the one described above with (b1, b, g) = (4, 2, 7) and K = 7/6.")),
                    Paragraph(Text(
                        "For N = 21 the number windowModulus(N) is 12 and d = 4 is admissible, so the rank exceeds "
                        + "the rank bound by at least 14/3 units of size 2^20. The page on the gap outside the "
                        + "windows gives 4 units.")),
                    Paragraph(Text(
                        "The hypotheses are needed; except where a page is named, these examples are checked by "
                        + "hand and not part of the formal statement. No condition N >= 1 is needed, since an odd N "
                        + "is at least 1. For N = 1 the page on simplex-type codes gives a law whose rank equals "
                        + "the rank bound, so d = 1 fails there. For N = 9 the largest admissible d is 2, and the "
                        + "theorem gives rank at least 11863. The law with weight 1/2 on {1, ..., 5} and on {6, "
                        + "..., 9} is fair and has rank 1280, but its flip value at {1, 6} is -1. The weight 1 on "
                        + "the empty set has all flip values 1 and rank 1, but it is not fair. For even N this "
                        + "proof gives only the factors 1 and 49/72; whether the factor 7/6 holds there is not "
                        + "decided here."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-linear-gap-mod-two"),
                DeclarationHandle.Create(Prefix + "rank_add_mul_le_of_mod_two"),
                H("The linear gap for N = 2 mod 4"),
                StatementSource.FromAuthor(Disp(Seq(
                    Every, Congruent(2, 4), Sp, Implies, Sp, Admissible, Laws,
                    ScaledBound(D(7, 2), D(4, 9)), Sp, Le, Sp, D(7, 2), Sp, Rank))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For N = 2 mod 4 the rank exceeds the rank bound by at least (49/72) d 2^(N - 1). The "
                        + "statement is multiplied by 72 so that it is an inequality of natural numbers. The number "
                        + "windowModulus(N) is (N + 2)/2. The proof is the one described above with "
                        + "(b1, b, g) = (2, 16, 49/2) and K = 49/72. Here the middle range D < a <= (P + D)/2 "
                        + "determines the factor.")),
                    Paragraph(Text(
                        "The hypotheses are needed; except where a page is named, these examples are checked by "
                        + "hand and not part of the formal statement. No condition N >= 1 is needed, since N = 2 "
                        + "mod 4 gives N >= 2. For N = 2 the page on simplex-type codes gives a law whose rank "
                        + "equals the rank bound, so d = 1 fails there. For N = 10 the largest admissible d is 2, "
                        + "and the theorem gives rank at least 21178. The law with weight 1/2 on {1, ..., 5} and on "
                        + "{6, ..., 10} is fair and has rank 2048, but its flip value at {1, 6} is -1. The weight 1 "
                        + "on the empty set has all flip values 1 and rank 1, but it is not fair. The condition N = "
                        + "2 mod 4 can be dropped if N >= 1 is assumed; the next theorem is the result."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-linear-gap-rank"),
                DeclarationHandle.Create(Prefix + "rank_add_mul_le"),
                H("The linear gap for every N >= 1"),
                StatementSource.FromAuthor(Disp(Seq(
                    Positive, Sp, Implies, Sp, Admissible, Laws,
                    ScaledBound(D(7, 2), D(4, 9)), Sp, Le, Sp, D(7, 2), Sp, Rank))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every N >= 1 the rank exceeds the rank bound by at least (49/72) d 2^(N - 1). This "
                        + "joins the three theorems above, since 1 and 7/6 are larger than 49/72. For N = 0 mod 4 "
                        + "and for odd N the theorems above are stronger.")),
                    Paragraph(Text(
                        "All hypotheses are needed. The examples given above for N = 0, for d = 1 in a window, for "
                        + "a negative flip value and for a law that is not fair apply here as well. They are "
                        + "checked by hand and not part of the formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-linear-gap-dimension-mod-zero"),
                DeclarationHandle.Create(Prefix + "rank_add_mul_le_dim_of_mod_zero"),
                H("The linear gap for the dimension of a feature map, N = 0 mod 4"),
                StatementSource.FromAuthor(Disp(Seq(
                    Positive, Sp, Land, Sp, Congruent(0, 4), Sp, Implies, Sp, Admissible, Features,
                    Bound, Sp, Plus, Sp, Dist, Sp, Cdot, Sp, HalfPower, Sp, Le, Sp, R))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let N >= 1 with N = 0 mod 4, and let d be admissible, that is, at most the distance from "
                        + "windowModulus(N) = N to every power of two. Every feature map of a nonnegative marginal "
                        + "reading of N unit-quaternion cells into a real Euclidean space has dimension at least 1 "
                        + "+ 2^(N - 1) rankFactor(N) + d 2^(N - 1).")),
                    Paragraph(Text(
                        "The reading is mixture_c for a fair law c. Its flip values are values of the reading and "
                        + "hence nonnegative. By the page on the feature rank the dimension is at least the rank of "
                        + "c, and the theorem on the rank for N = 0 mod 4 applies. This theorem and the next two "
                        + "are the strongest bounds on this page for the dimension of a feature map, each with the "
                        + "factor of its residue class.")),
                    Paragraph(Text(
                        "The hypotheses are needed; except where a page is named, these examples are checked by "
                        + "hand and not part of the formal statement. The zero reading of N = 0 cells is a marginal "
                        + "reading with a feature map of dimension 0. For N = 4 the page on simplex-type codes "
                        + "gives a nonnegative marginal reading with a feature map of dimension 145, the rank "
                        + "bound, so d = 1 fails there. The mixture of the law with weight 1/2 on {1, ..., 6} and "
                        + "on {7, ..., 12} is a marginal reading of twelve cells with a feature map of dimension "
                        + "8192 and takes the value -1, while the theorem gives 126977 for d = 4. The constant "
                        + "kernel 1 on twelve cells is nonnegative and has a feature map of dimension 1, but it is "
                        + "not a marginal reading. The condition N = 0 mod 4 has the same role as for the rank."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-linear-gap-dimension-odd"),
                DeclarationHandle.Create(Prefix + "rank_add_mul_le_dim_of_odd"),
                H("The linear gap for the dimension of a feature map, odd N"),
                StatementSource.FromAuthor(Disp(Seq(
                    Every, Congruent(1, 2), Sp, Implies, Sp, Admissible, Features,
                    ScaledBound(D(6), D(7)), Sp, Le, Sp, D(6), Sp, R))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For odd N and admissible d, every feature map of a nonnegative marginal reading of N "
                        + "unit-quaternion cells into a real Euclidean space has dimension at least 1 + 2^(N - 1) "
                        + "rankFactor(N) + (7/6) d 2^(N - 1). The statement is multiplied by 6. The proof is the "
                        + "one of the previous theorem, with the theorem on the rank for odd N. For nine cells d = "
                        + "2 is admissible, and the dimension is at least 11863; the page on the gap outside the "
                        + "windows gives 12289.")),
                    Paragraph(Text(
                        "The hypotheses are needed; except where a page is named, these examples are checked by "
                        + "hand and not part of the formal statement. For N = 1 the page on simplex-type codes "
                        + "gives a nonnegative marginal reading with a feature map of dimension 5, the rank bound, "
                        + "so d = 1 fails there. The mixture of the law with weight 1/2 on {1, ..., 5} and on {6, "
                        + "..., 9} is a marginal reading of nine cells with a feature map of dimension 1280 and "
                        + "takes the value -1. The constant kernel 1 on nine cells is nonnegative and has a feature "
                        + "map of dimension 1, but it is not a marginal reading. The condition that N is odd has "
                        + "the same role as for the rank."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-linear-gap-dimension-mod-two"),
                DeclarationHandle.Create(Prefix + "rank_add_mul_le_dim_of_mod_two"),
                H("The linear gap for the dimension of a feature map, N = 2 mod 4"),
                StatementSource.FromAuthor(Disp(Seq(
                    Every, Congruent(2, 4), Sp, Implies, Sp, Admissible, Features,
                    ScaledBound(D(7, 2), D(4, 9)), Sp, Le, Sp, D(7, 2), Sp, R))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For N = 2 mod 4 and admissible d, every feature map of a nonnegative marginal reading of "
                        + "N unit-quaternion cells into a real Euclidean space has dimension at least 1 + 2^(N - 1) "
                        + "rankFactor(N) + (49/72) d 2^(N - 1). The statement is multiplied by 72. The proof is the "
                        + "same, with the theorem on the rank for N = 2 mod 4.")),
                    Paragraph(Text(
                        "The hypotheses are needed; except where a page is named, these examples are checked by "
                        + "hand and not part of the formal statement. For N = 2 the page on simplex-type codes "
                        + "gives a nonnegative marginal reading with a feature map of dimension 17, the rank bound, "
                        + "so d = 1 fails there. The mixture of the law with weight 1/2 on {1, ..., 5} and on {6, "
                        + "..., 10} is a marginal reading of ten cells with a feature map of dimension 2048 and "
                        + "takes the value -1, while the theorem gives at least 21178 for d = 2. The constant "
                        + "kernel 1 on ten cells is nonnegative and has a feature map of dimension 1, but it is not "
                        + "a marginal reading. The condition N = 2 mod 4 can be dropped if N >= 1 is assumed; the "
                        + "next theorem is the result."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-linear-gap-dimension"),
                DeclarationHandle.Create(Prefix + "rank_add_mul_le_dim"),
                H("The linear gap for the dimension of a feature map, every N >= 1"),
                StatementSource.FromAuthor(Disp(Seq(
                    Positive, Sp, Implies, Sp, Admissible, Features,
                    ScaledBound(D(7, 2), D(4, 9)), Sp, Le, Sp, D(7, 2), Sp, R))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every N >= 1 and admissible d, every feature map of a nonnegative marginal reading "
                        + "of N unit-quaternion cells into a real Euclidean space has dimension at least 1 + 2^(N - "
                        + "1) rankFactor(N) + (49/72) d 2^(N - 1). This follows from the three previous theorems, "
                        + "since 1 and 7/6 are larger than 49/72; for N = 0 mod 4 and for odd N they are stronger. "
                        + "The formal proof applies the theorem on the rank for every N >= 1 to the law of the "
                        + "reading.")),
                    Paragraph(Text(
                        "All hypotheses are needed. The examples given for the three previous theorems apply here "
                        + "as well: the zero reading of N = 0 cells, d = 1 for one cell, a reading that takes the "
                        + "value -1, and a constant kernel. They are checked by hand and not part of the formal "
                        + "statement, except for the reading of one cell, which is on the page on simplex-type "
                        + "codes."))),
                DescribeRole.Theorem))));
}
