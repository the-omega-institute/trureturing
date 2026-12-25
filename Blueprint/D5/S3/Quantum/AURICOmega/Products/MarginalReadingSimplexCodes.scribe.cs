using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingSimplexCodesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes.";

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

    private static Formula K { get; } = F.Id("K");

    private static Formula S { get; } = F.Id("S");

    private static Formula T { get; } = F.Id("T");

    private static Formula R { get; } = F.Id("r");

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula Fin(Formula size) => Seq(Op("Fin"), Sp, size);

    private static Formula Cells(Formula size) => Seq(Fin(size), Sp, To, Sp, Unit);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula SymmDiff(Formula first, Formula second) =>
        Seq(Open, first, Sp, Setminus, Sp, second, Close, Sp, Cup, Sp, Open, second, Sp, Setminus, Sp, first, Close);

    private static Formula Closed { get; } =
        Seq(Open, Forall, Sp, S, Sp, InMacro, Sp, K, Comma, Sp, Forall, Sp, T, Sp, InMacro, Sp, K, Comma, Sp,
            SymmDiff(S, T), Sp, InMacro, Sp, K, Close);

    private static Formula ContainsEmpty { get; } = Seq(Emptyset, Sp, InMacro, Sp, K);

    private static Formula Cover { get; } =
        Seq(Forall, Sp, Cell, Sp, InMacro, Sp, Fin(N), Comma, Sp, Exists, Sp, S, Sp, InMacro, Sp, K, Comma, Sp,
            Cell, Sp, InMacro, Sp, S);

    private static Formula CodeSum { get; } =
        Seq(Subscript(Sum, Seq(S, Sp, InMacro, Sp, K)), Sp, Superscript(D(4), Card(S)));

    private static Formula Bound { get; } =
        Seq(D(1), Sp, Plus, Sp, Superscript(D(2), Seq(N, Sp, Minus, Sp, D(1))), Sp, Op("rankFactor"), Open, N, Close);

    private static Formula Window { get; } =
        Seq(Forall, Sp, Kk, Comma, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp,
            D(2), Sp, Le, Sp, Kk, Sp, Implies, Sp,
            Superscript(D(2), Kk), Sp, Le, Sp, N, Sp, Plus, Sp, D(3), Sp, Implies, Sp,
            N, Sp, Le, Sp, Superscript(D(2), Kk), Sp, Implies, Esc);

    private static Formula Marginal(Formula reading) => Seq(Op("IsMarginalReading"), Open, reading, Close);

    private static Formula Nonneg { get; } =
        Seq(Open, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, D(0), Sp, Le, Sp, Kappa, Pair(X, Y), Close);

    private static Formula Feature(Formula size, Formula dim) =>
        Seq(Exists, Sp, Varphi, Colon, Open, Cells(size), Close, Sp, To, Sp, Superscript(Reals, dim), Comma, Sp,
            Forall, Sp, X, Comma, Sp, Y, Comma, Sp, Kappa, Pair(X, Y), Sp, Eq, Sp,
            Inner(Seq(Varphi, Open, X, Close), Seq(Varphi, Open, Y, Close)));

    private static Formula Points { get; } = F.Id("d");

    private static Formula ColumnMap { get; } = F.Id("f");

    private static Formula U { get; } = F.Id("u");

    private static Formula V { get; } = F.Id("v");

    private static Formula Fixed { get; } = Subscript(V, D(0));

    private static Formula A { get; } = F.Id("A");

    private static Formula B { get; } = F.Id("B");

    private static Formula Point { get; } = F.Id("i");

    private static Formula Column { get; } = Seq(ColumnMap, Open, Cell, Close);

    private static Formula Word { get; } = Seq(Subscript(Op("word"), ColumnMap), Open, U, Close);

    private static Formula MeetsOddly(Formula set) =>
        Seq(Op("Odd"), Open,
            Card(Seq(OpenBrace, Point, Sp, InMacro, Sp, U, Sp, Mid, Sp, Point, Sp, InMacro, Sp, set, CloseBrace)),
            Close);

    private static Formula HalfSubsets { get; } = Superscript(D(2), Seq(Points, Sp, Minus, Sp, D(1)));

    private static Formula ForallColumnMaps { get; } =
        Seq(Forall, Sp, N, Comma, Sp, Points, Sp, InMacro, Sp, Naturals, Comma, Sp,
            Forall, Sp, ColumnMap, Colon, Fin(N), Sp, To, Sp, Superscript(D(2), Fin(Points)), Comma, Esc);

    private static Formula NonemptySubset(Formula set) =>
        Seq(Forall, Sp, set, Sp, Subseteq, Sp, Fin(Points), Comma, Sp, set, Sp, Neq, Sp, Emptyset, Sp, Implies, Sp);

    private static Formula WordSizes { get; } =
        Seq(Open, NonemptySubset(U), Card(Word), Sp, Eq, Sp,
            Begin, Grp(F.Id("cases")),
            A, Sp, Amp, Sp, MeetsOddly(Fixed), Comma, RowBreak,
            B, Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")),
            End, Grp(F.Id("cases")), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every k >= 2 and every number N of cells with 2^k - 3 <= N <= 2^k, a linear binary code built "
        + "from the subsets of a d-element set attains the rank bound 1 + 2^(N-1) rankFactor(N). The bound is "
        + "the least feature dimension of a nonnegative marginal reading of N unit-quaternion cells exactly "
        + "for these N.",
        H("Simplex-type codes and the least rank for 2^k - 3 <= N <= 2^k cells"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-simplex-codes-word"),
                DeclarationHandle.Create(Prefix + "word"),
                H("The code word of a set of points"),
                StatementSource.FromAuthor(Disp(Seq(
                    Word, Sp, Eq, Sp,
                    OpenBrace, Cell, Sp, InMacro, Sp, Fin(N), Sp, Mid, Sp, MeetsOddly(Column), CloseBrace, Comma,
                    Quad, Sp, ColumnMap, Colon, Fin(N), Sp, To, Sp, Superscript(D(2), Fin(Points)), Comma, Sp,
                    U, Sp, Subseteq, Sp, Fin(Points)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A column map f gives each of N cells a subset of {0, ..., d-1}, the column of the cell. The "
                        + "word of a subset u is the set of cells whose column meets u in an odd number of points. In "
                        + "the arguments below it is written S_u."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-simplex-codes-odd-meetings"),
                DeclarationHandle.Create(Prefix + "card_odd_meet"),
                H("A nonempty set of points is met oddly by 2^(d-1) subsets"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Points, Sp, InMacro, Sp, Naturals, Comma, Sp, NonemptySubset(U),
                    Card(Seq(OpenBrace, V, Sp, Subseteq, Sp, Fin(Points), Sp, Mid, Sp, MeetsOddly(V), CloseBrace)),
                    Sp, Eq, Sp, HalfSubsets))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a point i of u. Adding i to a subset v that misses it, or removing i from a subset v that "
                        + "contains it, changes the parity of |u cap v|. This is an involution on the subsets of "
                        + "{0, ..., d-1}, so as many subsets meet u in an odd number of points as in an even number. "
                        + "There are 2^d subsets, hence 2^(d-1) of each kind.")),
                    Paragraph(Text(
                        "The set u must be nonempty; this is checked by hand and not part of the formal statement. "
                        + "Every subset meets the empty set in 0 points, so the number is 0 for u empty."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-simplex-codes-columns"),
                DeclarationHandle.Create(Prefix + "exists_code_of_column"),
                H("The code of a column map with at most two sizes of nonempty words"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallColumnMaps,
                    Open, Forall, Sp, Cell, Sp, InMacro, Sp, Fin(N), Comma, Sp, Column, Sp, Neq, Sp, Emptyset, Close,
                    Sp, Implies, Sp,
                    Open, Forall, Sp, Point, Sp, InMacro, Sp, Fin(Points), Comma, Sp,
                    Exists, Sp, Cell, Sp, InMacro, Sp, Fin(N), Comma, Sp,
                    Column, Sp, Eq, Sp, OpenBrace, Point, CloseBrace, Close, Sp, Implies, Esc,
                    NonemptySubset(Fixed), Forall, Sp, A, Comma, Sp, B, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    WordSizes, Sp, Implies, Esc,
                    Exists, Sp, K, Sp, Subseteq, Sp, Superscript(D(2), Fin(N)), Comma, Sp,
                    ContainsEmpty, Sp, Land, Sp, Closed, Sp, Land, Esc,
                    Open, Cover, Close, Sp, Land, Sp, CodeSum, Sp, Eq, Sp,
                    D(1), Sp, Plus, Sp, HalfSubsets, Sp, Superscript(D(4), A), Sp, Plus, Sp,
                    Open, HalfSubsets, Sp, Minus, Sp, D(1), Close, Sp, Superscript(D(4), B)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let f be a column map without empty columns in which every singleton is a column, and let v_0 "
                        + "be a nonempty subset of {0, ..., d-1}. Suppose the word of every nonempty u has A cells if "
                        + "|u cap v_0| is odd and B cells if it is even. Then the family K of all words contains the "
                        + "empty set, is closed under symmetric difference and covers every cell, and the sum of 4^|S| "
                        + "over K is 1 + 2^(d-1) 4^A + (2^(d-1) - 1) 4^B.")),
                    Paragraph(Text(
                        "The word of the empty set is empty, and the symmetric difference of the words of u and w is "
                        + "the word of the symmetric difference of u and w. A cell lies in the word of a singleton "
                        + "inside its column. If u and w are different, take a point i in exactly one of them; the "
                        + "cell with column {i} lies in exactly one of the two words. So the words are different. By "
                        + "the previous theorem 2^(d-1) sets u meet v_0 in an odd number of points; the remaining "
                        + "2^(d-1) - 1 nonempty sets meet it in an even number.")),
                    Paragraph(Text(
                        "Each hypothesis on f and v_0 is needed; these examples are checked by hand and not part of "
                        + "the formal statement. For d = 1, two cells with the columns {0} and empty, v_0 = {0} and "
                        + "A = B = 1 the formula gives 5, but a covering code on two cells has sum at least 17. For "
                        + "d = 2, one cell with the column {0}, v_0 = {0}, A = 1 and B = 0 the formula gives 10, but "
                        + "the only sums on one cell are 1 and 5. For d = 1, one cell with the column {0}, v_0 empty, "
                        + "A = 0 and B = 1 the formula gives 2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-simplex-codes-codes"),
                DeclarationHandle.Create(Prefix + "exists_code_rank_eq"),
                H("Codes attaining the rank bound for 2^k - 3 <= N <= 2^k cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Window,
                    Exists, Sp, K, Sp, Subseteq, Sp, Superscript(D(2), Fin(N)), Comma, Sp,
                    ContainsEmpty, Sp, Land, Sp, Closed, Sp, Land, Esc,
                    Open, Cover, Close, Sp, Land, Sp, CodeSum, Sp, Eq, Sp, Bound))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here rankFactor(N) is 5N - 2 for N = 0 mod 4, 5N - 1 for N = 1 mod 4 and 4N otherwise, "
                        + "as defined in the module on the rank bound, and the symmetric difference "
                        + "(S minus T) union (T minus S) is the support of the sum of two code words over the "
                        + "field with two elements. The proof is a single construction for every k.")),
                    Paragraph(Text(
                        "A column map f sends each cell a to a subset f(a) of {0, ..., d-1}. For every subset u "
                        + "of {0, ..., d-1} let S_u be the set of cells a with |u cap f(a)| odd, and let K be "
                        + "the family of all S_u. Then S_u for u empty is empty and the symmetric difference "
                        + "of S_u and S_w is S_v for v the symmetric difference of u and w, so K is a linear "
                        + "code. If no column is empty, every cell lies in S_u for u a singleton inside its "
                        + "column; if every singleton is a column, distinct u give distinct S_u. For u "
                        + "nonempty exactly 2^(d-1) subsets v of {0, ..., d-1} meet u in an odd number of "
                        + "points, which determines |S_u| from the number of cells with each column.")),
                    Paragraph(Text(
                        "Let d >= 1, M = 2^d - 1, h = 2^(d-1), and enumerate the subsets of {0, ..., d-1} as "
                        + "col(0), ..., col(2^d - 1) with col(0) empty. For N = M + r with r = 0, 1, M - 1 or M, "
                        + "cell a < N takes the column col(a mod M + 1), so every nonempty subset is a column "
                        + "once or twice. The four cases, with the sizes of the 2^d - 1 nonempty code words: "
                        + "N = 2^d - 1, every nonempty column once, all words of size h, rank "
                        + "1 + N 2^(N+1). N = 2^d, one column v_0 twice, h words of size h + 1 and h - 1 "
                        + "words of size h, rank 1 + 2^(N-1) (5N - 2). N = 2^(d+1) - 2, every nonempty "
                        + "column twice, all words of size 2h, rank 1 + N 2^(N+1). N = 2^(d+1) - 3, every "
                        + "nonempty column twice except one column v_0 once, h words of size 2h - 1 and "
                        + "h - 1 words of size 2h, rank 1 + 2^(N-1) (5N - 1). The words of the larger or "
                        + "smaller size are those S_u with |u cap v_0| odd. The residue of N mod 4 is 3 and 0 in "
                        + "the first two cases for d >= 2, and 2 and 1 in the last two cases for every d >= 1, "
                        + "so each rank equals 1 + 2^(N-1) rankFactor(N). The window "
                        + "2^k - 3 <= N <= 2^k is covered by d = k - 1 for its two lower values and by d = k "
                        + "for its two upper values.")),
                    Paragraph(Text(
                        "For example N = 13, 14, 15 and 16 give the ranks 1 + 2^12 * 64, 1 + 2^13 * 56, "
                        + "1 + 2^14 * 60 and 1 + 2^15 * 78."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-simplex-codes-least-dimension"),
                DeclarationHandle.Create(Prefix + "isLeast_feature_dim_iff"),
                H("The rank bound is the least feature dimension exactly for 2^k - 3 <= N <= 2^k cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Op("IsLeast"), Sp,
                    OpenBrace, R, Sp, InMacro, Sp, Naturals, Sp, Mid, Sp,
                    Exists, Sp, Kappa, Colon, Open, Cells(N), Close, Sp, To, Sp, Open, Cells(N), Close, Sp, To, Sp,
                    Reals, Comma, Esc,
                    Marginal(Kappa), Sp, Land, Sp, Nonneg, Sp, Land, Sp, Feature(N, R), CloseBrace, Sp,
                    Open, Bound, Close, Esc,
                    Iff, Sp, Exists, Sp, Kk, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    D(2), Sp, Le, Sp, Kk, Sp, Land, Sp,
                    Superscript(D(2), Kk), Sp, Le, Sp, N, Sp, Plus, Sp, D(3), Sp, Land, Sp,
                    N, Sp, Le, Sp, Superscript(D(2), Kk)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The number 1 + 2^(N-1) rankFactor(N) is the least dimension of a real Euclidean space "
                        + "carrying a feature map of some nonnegative marginal reading of N unit-quaternion "
                        + "cells exactly when 2^k - 3 <= N <= 2^k for some k >= 2. Every feature map of a "
                        + "nonnegative marginal reading of N >= 1 cells has at least this dimension by the "
                        + "rank bound, so for every other N >= 1 no such feature map has this dimension and "
                        + "the least dimension is larger. For N = 0 the zero reading has a feature map of "
                        + "dimension 0, the number is 1, and no k qualifies.")),
                    Paragraph(Text(
                        "If N lies in such a window, the uniform law on the code above is a fair law because "
                        + "the code covers every cell, so its mixture is a marginal reading. Its flip values "
                        + "are 0 or 1, hence nonnegative, and the least value of a marginal reading is its "
                        + "least flip value, so the reading is nonnegative everywhere. Its least feature "
                        + "dimension is its rank, the sum of 4^|S| over the code, which equals the bound.")),
                    Paragraph(Text(
                        "Conversely, let N >= 1 and let a nonnegative marginal reading have a feature map of "
                        + "this dimension. The reading is the mixture of a fair law with nonnegative flip "
                        + "values, and its least feature dimension is the rank of that law, so the rank "
                        + "equals the bound. The equality case of the rank bound then gives a k with "
                        + "N = 2^k if N = 0 mod 4, N + 3 = 2^(k+1) if N = 1 mod 4, N + 2 = 2^(k+1) if "
                        + "N = 2 mod 4 and N + 1 = 2^k if N = 3 mod 4. The exponents too small for a window "
                        + "are excluded by N >= 1 and the residue of N, so N lies in a window.")),
                    Paragraph(Text(
                        "For N = 9, the first number of cells outside the windows, the bound is "
                        + "1 + 2^8 * 44 = 11265. The page on the gap outside the windows proves that the rank "
                        + "is then at least 11265 + 4^5 = 12289. Checked by hand and not part of the formal "
                        + "statement: this value 12289 = 1 + 3 * 4^6 is attained by the uniform law on the "
                        + "four sets empty, {1, ..., 6}, {1, 2, 3, 7, 8, 9}, {4, ..., 9}."))),
                DescribeRole.Theorem))));
}
