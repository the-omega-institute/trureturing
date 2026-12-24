using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingRepeatedSimplexDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Inner(Formula left, Formula right) => Seq(Langle, Sp, left, Comma, Sp, right, Sp, Rangle);

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Unit { get; } = Seq(Op("unitary"), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula Dimension { get; } = F.Id("d");

    private static Formula Copies { get; } = F.Id("q");

    private static Formula Exponent { get; } = F.Id("p");

    private static Formula K { get; } = F.Id("K");

    private static Formula S { get; } = F.Id("S");

    private static Formula T { get; } = F.Id("T");

    private static Formula A { get; } = F.Id("A");

    private static Formula C { get; } = F.Id("c");

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula FinN { get; } = Seq(Op("Fin"), Sp, N);

    private static Formula Cells { get; } = Seq(FinN, Sp, To, Sp, Unit);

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
        Seq(Forall, Sp, Cell, Sp, InMacro, Sp, FinN, Comma, Sp, Exists, Sp, S, Sp, InMacro, Sp, K, Comma, Sp,
            Cell, Sp, InMacro, Sp, S);

    private static Formula CodeSum { get; } =
        Seq(Subscript(Sum, Seq(S, Sp, InMacro, Sp, K)), Sp, Superscript(D(4), Card(S)));

    private static Formula CodeLaw { get; } = Subscript(Op("codeLaw"), K);

    private static Formula Fair(Formula weights) => Seq(Op("IsFairLaw"), Open, weights, Close);

    private static Formula FlipsNonneg(Formula weights) =>
        Seq(Open, Forall, Sp, A, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Le, Sp,
            Subscript(Op("mixture"), weights), Pair(D(1), Seq(Op("signFlip"), Open, A, Close)), Close);

    private static Formula Rank(Formula weights) =>
        Seq(Subscript(Sum, Seq(S, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Lt, Sp, weights, Open, S, Close)), Sp,
            Superscript(D(4), Card(S)));

    private static Formula Columns { get; } =
        Seq(Open, Superscript(D(2), Dimension), Sp, Minus, Sp, D(1), Close);

    private static Formula Repeated { get; } =
        Seq(Forall, Sp, Dimension, Comma, Sp, Copies, Comma, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp,
            D(1), Sp, Le, Sp, Copies, Sp, Implies, Sp,
            N, Sp, Eq, Sp, Copies, Sp, Columns, Sp, Implies, Esc);

    private static Formula RepeatedRank { get; } =
        Seq(D(1), Sp, Plus, Sp, Columns, Sp,
            Superscript(D(4), Seq(Copies, Sp, Superscript(D(2), Seq(Dimension, Sp, Minus, Sp, D(1))))));

    private static Formula Triple { get; } =
        Seq(Forall, Sp, Exponent, Comma, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp,
            D(2), Sp, Le, Sp, Exponent, Sp, Implies, Sp,
            N, Sp, Eq, Sp, D(3), Sp, Cdot, Sp, Superscript(D(2), Exponent), Sp, Minus, Sp, D(3), Sp, Implies, Esc);

    private static Formula HalfPower { get; } = Superscript(D(2), Seq(N, Sp, Minus, Sp, D(1)));

    private static Formula TripleRank { get; } =
        Seq(D(1), Sp, Plus, Sp, HalfPower, Sp, Op("rankFactor"), Open, N, Close, Sp, Plus, Sp,
            Superscript(D(2), Exponent), Sp, HalfPower);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The simplex code of dimension d with every cell repeated q >= 1 times has q(2^d - 1) cells, and its "
        + "uniform law is a fair law with nonnegative flip values and rank 1 + (2^d - 1) 4^(q 2^(d-1)). This is the "
        + "dimension of a feature map of a nonnegative marginal reading. For three copies and N = 3 * 2^p - 3 cells "
        + "with p >= 2 the rank is 1 + 2^(N-1) rankFactor(N) + 2^p 2^(N-1), the rank bound plus 2^p 2^(N-1).",
        H("Repeated simplex codes and the ranks of their laws"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-repeated-simplex-code"),
                DeclarationHandle.Create(Prefix + "exists_code_rank_eq_repeated"),
                H("The repeated simplex code"),
                StatementSource.FromAuthor(Disp(Seq(
                    Repeated,
                    Exists, Sp, K, Sp, Subseteq, Sp, Superscript(D(2), FinN), Comma, Sp,
                    ContainsEmpty, Sp, Land, Sp, Closed, Sp, Land, Esc,
                    Open, Cover, Close, Sp, Land, Sp, CodeSum, Sp, Eq, Sp, RepeatedRank))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The symmetric difference (S minus T) union (T minus S) is the support of the sum of two "
                        + "code words over the field with two elements. So K is a linear binary code on N cells "
                        + "in which every cell lies in some word. The simplex code of dimension d has one cell for "
                        + "each nonempty subset v of {0, ..., d-1} and one word for each subset u, the set of the "
                        + "cells v with |u cap v| odd. The code of the theorem repeats every cell q times.")),
                    Paragraph(Text(
                        "For d >= 1 the q(2^d - 1) cells are numbered by the pairs of a copy, one of q, and a nonempty "
                        + "subset of {0, ..., d-1}. The column map sends a cell to its subset. No column is empty, and "
                        + "every singleton is a column because q >= 1. For u nonempty exactly 2^(d-1) subsets meet u "
                        + "in an odd number of points, and none of them is empty, so the word of u has q 2^(d-1) "
                        + "cells. The theorem on the code of a column map, on the page on simplex-type codes, with "
                        + "both sizes A and B equal to q 2^(d-1), gives a covering code K with the sum "
                        + "1 + 2^(d-1) 4^A + (2^(d-1) - 1) 4^A = 1 + (2^d - 1) 4^(q 2^(d-1)). For d = 0 there are no "
                        + "cells, and the family that contains only the empty set has sum 1.")),
                    Paragraph(Text(
                        "The hypothesis q >= 1 is needed exactly when d >= 1; this is checked by hand and not part of "
                        + "the formal statement. For q = 0 there are no cells, so the sum over any family is at most "
                        + "1, while the formula gives 2^d. For d = 0 the statement also holds for q = 0."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-repeated-simplex-code-law"),
                DeclarationHandle.Create(Prefix + "exists_codeLaw_rank_eq_repeated"),
                H("The uniform law on a repeated simplex code"),
                StatementSource.FromAuthor(Disp(Seq(
                    Repeated,
                    Exists, Sp, K, Sp, Subseteq, Sp, Superscript(D(2), FinN), Comma, Sp,
                    ContainsEmpty, Sp, Land, Sp, Closed, Sp, Land, Sp, Fair(CodeLaw), Sp, Land, Esc,
                    FlipsNonneg(CodeLaw), Sp, Land, Sp, Rank(CodeLaw), Sp, Eq, Sp, RepeatedRank))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The code law of K puts weight 1/|K| on each member of K and weight zero on every other "
                        + "set of cells. A fair law is a family of nonnegative weights in which, for every cell, "
                        + "the sets containing the cell and the sets missing it each carry total weight 1/2. The "
                        + "flip value at A is the sum over all sets S of the weight of S times (-1)^|S cap A|. The "
                        + "rank is the sum of 4^|S| over the sets S of positive weight.")),
                    Paragraph(Text(
                        "Take the code K of the previous theorem. By the page on code laws, the law of a closed "
                        + "family is fair exactly when the family covers every cell, the flip values of the law "
                        + "of a linear code are 0 or 1, and the rank of a code law is the sum of 4^|S| over the "
                        + "members of the family.")),
                    Paragraph(Text(
                        "The hypothesis q >= 1 is needed for the reason given above: for q = 0 the rank is at most 1, "
                        + "and for d >= 1 the formula gives 2^d >= 2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-repeated-simplex-dimension"),
                DeclarationHandle.Create(Prefix + "exists_feature_dim_eq_repeated"),
                H("A nonnegative marginal reading with a feature map of this dimension"),
                StatementSource.FromAuthor(Disp(Seq(
                    Repeated,
                    Exists, Sp, Kappa, Colon, Open, Cells, Close, Sp, To, Sp, Open, Cells, Close, Sp, To, Sp,
                    Reals, Comma, Esc,
                    Op("IsMarginalReading"), Open, Kappa, Close, Sp, Land, Sp,
                    Open, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, D(0), Sp, Le, Sp, Kappa, Pair(X, Y), Close, Sp,
                    Land, Esc,
                    Exists, Sp, Varphi, Colon, Open, Cells, Close, Sp, To, Sp, Superscript(Reals, RepeatedRank), Comma,
                    Sp, Forall, Sp, X, Comma, Sp, Y, Comma, Sp, Kappa, Pair(X, Y), Sp, Eq, Sp,
                    Inner(Seq(Varphi, Open, X, Close), Seq(Varphi, Open, Y, Close))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For q >= 1 and N = q(2^d - 1) some nonnegative marginal reading of N unit-quaternion cells is "
                        + "the inner product of a feature map into the real Euclidean space of dimension "
                        + "1 + (2^d - 1) 4^(q 2^(d-1)). So this number is an upper bound for the smallest feature "
                        + "dimension that nonnegative marginal readings of N cells reach. The theorem gives existence "
                        + "only; it does not say that the number is that smallest dimension.")),
                    Paragraph(Text(
                        "The reading is the mixture of the code law of the previous theorem, the sum over all sets S "
                        + "of the weight of S times the product of the overlaps inner(x_a, y_a) over the cells a of S. "
                        + "It is a marginal reading because the law is fair. The least value of a marginal reading is "
                        + "its least flip value, so the reading is nonnegative everywhere. By the page on the feature "
                        + "rank, the mixture of nonnegative weights has a feature map whose dimension is the rank of "
                        + "the weights.")),
                    Paragraph(Text(
                        "The hypothesis q >= 1 comes from the code law, where it is needed for d >= 1. Checked by hand "
                        + "and not part of the formal statement: for q = 0 there are no cells, every reading is "
                        + "constant, and a constant c >= 0 has a feature map of dimension 1, which can be extended by "
                        + "zeros, so the conclusion here still holds."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-repeated-simplex-triple-rank"),
                DeclarationHandle.Create(Prefix + "exists_rank_eq_triple"),
                H("A fair law of rank 1 + 2^(N-1) rankFactor(N) + 2^p 2^(N-1) for N = 3 * 2^p - 3"),
                StatementSource.FromAuthor(Disp(Seq(
                    Triple,
                    Exists, Sp, C, Colon, Superscript(D(2), FinN), Sp, To, Sp, Reals, Comma, Sp,
                    Fair(C), Sp, Land, Sp, FlipsNonneg(C), Sp, Land, Esc,
                    Rank(C), Sp, Eq, Sp, TripleRank))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here rankFactor(N) is 5N - 2 for N = 0 mod 4, 5N - 1 for N = 1 mod 4 and 4N otherwise, "
                        + "as defined in the module on the rank bound. By that page the rank of a fair law with "
                        + "nonnegative flip values on N >= 1 cells is at least 1 + 2^(N-1) rankFactor(N). The law "
                        + "of the theorem exceeds this bound by 2^p 2^(N-1). The theorem gives one law with this "
                        + "rank; it does not say that no other law has a smaller rank. By the previous theorem the "
                        + "number is also the dimension of a feature map of a nonnegative marginal reading of N "
                        + "cells.")),
                    Paragraph(Text(
                        "The law is the uniform law on the simplex code of dimension p with every cell repeated "
                        + "three times. It has 3(2^p - 1) = N cells and rank 1 + (2^p - 1) 4^(3 * 2^(p-1)). For "
                        + "p >= 2 write 2^(p-2) = n + 1. Then N = 12n + 9, so N = 1 mod 4 and "
                        + "rankFactor(N) = 5N - 1 = 60n + 44. The nonempty words have 6n + 6 cells, and "
                        + "4^(6n+6) = 16 * 2^(N-1). Both forms of the rank are therefore equal to "
                        + "1 + (64n + 48) 2^(N-1).")),
                    Paragraph(Text(
                        "For p = 2 there are 9 cells and three nonempty words of 6 cells, and the rank is "
                        + "1 + 3 * 4^6 = 12289. For p = 3 there are 21 cells and seven nonempty words of 12 cells, "
                        + "and the rank is 1 + 7 * 4^12 = 117440513.")),
                    Paragraph(Text(
                        "The hypothesis p >= 2 is needed; this is checked by hand and not part of the formal "
                        + "statement. For p = 0 there are no cells, the rank is at most 1, and the formula gives "
                        + "2. For p = 1 there are 3 cells, the repeated code has rank 1 + 4^3 = 65, and the formula "
                        + "gives 57. No other law with nonnegative flip values helps: on three cells the "
                        + "rank 57 requires all three pairs and exactly two singletons, {0} and {1} say. The "
                        + "fairness of each cell then makes the flip value at {0, 1} equal to "
                        + "-2(c({0}) + c({1})), which is negative."))),
                DescribeRole.Theorem))));
}
