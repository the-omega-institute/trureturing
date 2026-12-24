using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingWindowGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingWindowGap.";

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

    private static Formula OutsideWindows { get; } =
        Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp, D(1), Sp, Le, Sp, N, Sp, Land, Sp,
            Neg, Sp, Open, Exists, Sp, Kk, Sp, InMacro, Sp, Naturals, Comma, Sp,
            D(2), Sp, Le, Sp, Kk, Sp, Land, Sp,
            Superscript(D(2), Kk), Sp, Le, Sp, N, Sp, Plus, Sp, D(3), Sp, Land, Sp,
            N, Sp, Le, Sp, Superscript(D(2), Kk), Close, Sp, Implies, Esc);

    private static Formula Improved { get; } =
        Seq(D(1), Sp, Plus, Sp, Superscript(D(2), Seq(N, Sp, Minus, Sp, D(1))), Sp,
            Op("rankFactor"), Open, N, Close, Sp, Plus, Sp,
            Superscript(D(4), Seq(Lfloor, Sp, N, Slash, D(2), Rfloor, Sp, Plus, Sp, D(1))));

    private static Formula FlipsNonneg { get; } =
        Seq(Open, Forall, Sp, A, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Le, Sp,
            Subscript(Op("mixture"), C), Pair(D(1), Seq(Op("signFlip"), Open, A, Close)), Close);

    private static Formula Rank { get; } =
        Seq(Subscript(Sum, Seq(S, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Lt, Sp, C, Open, S, Close)), Sp,
            Superscript(D(4), Seq(Lvert, Sp, S, Sp, Rvert)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For N >= 1 cells outside the windows 2^k - 3 <= N <= 2^k with k >= 2, a fair law with nonnegative flip "
        + "values has rank at least 1 + 2^(N - 1) rankFactor(N) + 4^(floor(N/2) + 1), and every feature map of a "
        + "nonnegative marginal reading has at least this dimension. For N = 9 this is 12289.",
        H("A gap above the rank bound outside the windows 2^k - 3 <= N <= 2^k"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-window-gap-rank"),
                DeclarationHandle.Create(Prefix + "rank_add_gap_le"),
                H("Outside the windows the rank exceeds the bound by at least 4^(floor(N/2) + 1)"),
                StatementSource.FromAuthor(Disp(Seq(
                    OutsideWindows,
                    Forall, Sp, C, Colon, Superscript(D(2), FinN), Sp, To, Sp, Reals, Comma, Sp,
                    Op("IsFairLaw"), Open, C, Close, Sp, Land, Sp, FlipsNonneg, Sp, Implies, Esc,
                    Improved, Sp, Le, Sp, Rank))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let N >= 1 and suppose that no k >= 2 satisfies 2^k <= N + 3 and N <= 2^k; the first such "
                        + "numbers are N = 9, 10, 11, 12 and then 17, ..., 28. Then the rank of every fair law c on "
                        + "N cells with nonnegative flip values, the sum of 4^|S| over the sets S of positive "
                        + "weight, is at least the bound 1 + 2^(N - 1) rankFactor(N) of the page on the rank bound "
                        + "plus 4^(floor(N/2) + 1). The added term is 2^(N + 2) for even N and 2^(N + 1) for odd "
                        + "N. By the page on simplex-type codes the bound itself is attained exactly at the other "
                        + "N >= 1, so the least rank either equals the bound or exceeds it by at least this term.")),
                    Paragraph(Text(
                        "Suppose the rank is smaller. By the budget for the excesses on the page on code counting, "
                        + "every set of positive weight with more than N/2 cells then has a tight size, "
                        + "floor(N/2) + 1 or, for N = 1 mod 4, also floor(N/2) + 2, and the deficits "
                        + "c(empty set) - c(S) of these sets sum to less than c(empty set). By the page on "
                        + "deficits, all members of their code span K have positive weight, and the same budget "
                        + "leaves only N/2 and the tight sizes for the nonempty members of K.")),
                    Paragraph(Text(
                        "Two estimates now fix the sum of 2 |S| - N over the nonempty members S of K. Fairness "
                        + "gives mean set size N/2, and no set is heavier than the empty set, so the sum is at "
                        + "least N. Each cell lies in at most half of the members of K, so the sum is at most N. "
                        + "Hence it equals N. The family K has 2^d members, and either all or exactly half of "
                        + "them have even size. This gives N = 2^d for N = 0 mod 4, N + 2 = 2^(d + 1) for "
                        + "N = 2 mod 4 and N + 1 = 2^d for N = 3 mod 4, all inside a window. For N = 1 mod 4 it "
                        + "gives N + 3 = 2^(d + 1), again inside a window, or all nonempty members of K have "
                        + "floor(N/2) + 2 cells and there are N/3 of them. In this last case the members of K "
                        + "alone contribute 1 + 2^(N - 1) (16 N/3) to the rank, which for N >= 9 is at least the "
                        + "claimed 1 + 2^(N - 1) (5 N + 3).")),
                    Paragraph(Text(
                        "For N = 9 the theorem gives 11265 + 1024 = 12289 = 1 + 3 * 4^6. Checked by hand and not "
                        + "part of the formal statement: with the cells numbered from 1, the uniform law on the "
                        + "four sets empty, {1, ..., 6}, {4, ..., 9} and {1, 2, 3, 7, 8, 9} attains this value. "
                        + "The family is closed under symmetric difference and covers every cell, so by the page "
                        + "on code laws this is a fair law with flip values 0 and 1 and rank 1 + 3 * 4^6.")),
                    Paragraph(Text(
                        "The added term is not exact for every N. For N = 10, 11 and 12 the theorem gives 24577, "
                        + "49153 and 135169, while the least ranks are 24833, 62465 and 139265. These three least "
                        + "ranks are proved on paper only; they are not checked in Lean and not part of the formal "
                        + "statement.")),
                    Paragraph(Text(
                        "The hypotheses are needed; except where a page is named, these examples are checked by "
                        + "hand and not part of the formal statement. N = 0 lies in no window, but the law with "
                        + "weight 1 on the empty set, the only set of cells, has rank 1, while the claimed bound "
                        + "would be 1 + 0 + 4 = 5. For N in a window the page on simplex-type codes gives a law "
                        + "whose rank equals the bound without the added term. For N = 9 the law with weight 1/2 "
                        + "on {1, ..., 5} and on {6, ..., 9} is fair and has rank 4^5 + 4^4 = 1280, but its flip "
                        + "value at {1, 6} is -1. The weight 1 on the empty set has all flip values 1 and rank 1, "
                        + "but it is not fair for N >= 1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-window-gap-dimension"),
                DeclarationHandle.Create(Prefix + "rank_add_gap_le_dim"),
                H("The same gap for the dimension of a feature map"),
                StatementSource.FromAuthor(Disp(Seq(
                    OutsideWindows,
                    Forall, Sp, Kappa, Colon, Open, Cells, Close, Sp, To, Sp, Open, Cells, Close, Sp, To, Sp,
                    Reals, Comma, Esc,
                    Op("IsMarginalReading"), Open, Kappa, Close, Sp, Land, Sp,
                    Open, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, D(0), Sp, Le, Sp, Kappa, Pair(X, Y), Close, Sp,
                    Implies, Esc,
                    Forall, Sp, R, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Forall, Sp, Varphi, Colon, Open, Cells, Close, Sp, To, Sp, Superscript(Reals, R), Comma, Esc,
                    Open, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, Kappa, Pair(X, Y), Sp, Eq, Sp,
                    Inner(Seq(Varphi, Open, X, Close), Seq(Varphi, Open, Y, Close)), Close, Sp, Implies, Sp,
                    Improved, Sp, Le, Sp, R))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For the same N, every feature map of a nonnegative marginal reading of N unit-quaternion "
                        + "cells into a real Euclidean space has dimension at least "
                        + "1 + 2^(N - 1) rankFactor(N) + 4^(floor(N/2) + 1). The reading is mixture_c for a fair "
                        + "law c, its flip values are values of the reading and hence nonnegative, and the "
                        + "dimension is at least the rank of c by the page on the feature rank. For nine cells "
                        + "every such feature map has dimension at least 12289.")),
                    Paragraph(Text(
                        "The hypotheses on N are needed for the reasons given above: the zero reading of N = 0 "
                        + "cells has a feature map of dimension 0, and for N in a window the page on simplex-type "
                        + "codes gives a nonnegative marginal reading with a feature map of dimension "
                        + "1 + 2^(N - 1) rankFactor(N). Nonnegativity is needed as well; checked by hand and not "
                        + "part of the formal statement, the mixture of the law with weight 1/2 on {1, ..., 5} "
                        + "and on {6, ..., 9} is a marginal reading of nine cells with a feature map of dimension "
                        + "1280 and takes the value -1."))),
                DescribeRole.Theorem))));
}
