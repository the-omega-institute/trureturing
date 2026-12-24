using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingFeatureRankDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingFeatureRank.";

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

    private static Formula Value(Formula set) => Seq(C, Open, set, Close);

    private static Formula Mixture(Formula weights) =>
        Subscript(Seq(Operatorname, Grp(F.Id("mixture"))), weights);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For nonnegative weights on the sets of N unit-quaternion cells, the mixture of products of "
        + "cell overlaps has least feature dimension the sum of 4^|S| over the sets S of positive weight.",
        H("Feature dimension of a mixture of products of cell overlaps"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-feature-rank"),
                DeclarationHandle.Create(Prefix + "least_feature_rank"),
                H("Least feature dimension of a mixture"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Forall, Sp, C, Colon, Superscript(D(2), FinN), Sp, To, Sp, Reals, Comma, Esc,
                    Open, Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Esc,
                    D(0), Sp, Le, Sp, Value(S), Close, Sp, Implies, Sp,
                    Operatorname, Grp(F.Id("IsLeast")), Sp,
                    OpenBrace, F.Id("r"), Sp, InMacro, Sp, Naturals, Sp, Mid, Sp,
                    Exists, Sp, Varphi, Colon, Open, Cells, Close, Sp, To, Sp, Superscript(Reals, F.Id("r")),
                    Comma, Esc,
                    Forall, Sp, X, Comma, Sp, Y, Colon, Cells, Comma, Esc,
                    Mixture(C), Pair(X, Y), Sp, Eq, Sp,
                    Inner(Seq(Varphi, Open, X, Close), Seq(Varphi, Open, Y, Close)),
                    CloseBrace, Sp,
                    Open, Subscript(Sum, Seq(S, Sp, Subseteq, Sp, FinN, Comma, Sp, D(0), Sp, Lt, Sp, Value(S))), Sp,
                    Superscript(D(4), Seq(Lvert, Sp, S, Sp, Rvert)), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let c be nonnegative weights on the sets of N cells and write "
                        + "mixture_c(x, y) for the sum over all sets S of c(S) times the product of the "
                        + "overlaps inner(x_a, y_a) over the cells a of S. The least dimension of a real "
                        + "Euclidean space carrying a feature map of this mixture is the sum of 4^|S| "
                        + "over the sets S with c(S) > 0. No fairness condition on the weights is "
                        + "needed, and every N is allowed, including N = 0.")),
                    Paragraph(Text(
                        "Upper bound. Write the overlap of two quaternions as the sum of the products of "
                        + "their four coordinates. Then the product of the overlaps over S is a sum of "
                        + "4^|S| products, one for each choice i of a quaternion coordinate i_a in every "
                        + "cell a of S. The feature vector of x has one coordinate "
                        + "sqrt(c(S)) times the product of the coordinates (x_a)_(i_a) over a in S for each "
                        + "set S of positive weight and each such choice i; sets of weight zero "
                        + "contribute nothing.")),
                    Paragraph(Text(
                        "Lower bound. Sample every cell at the five unit quaternions -1, 1, i, j and k, "
                        + "which gives 5^N grid configurations. The five by five matrix of the "
                        + "coordinates (1, re q, imI q, imJ q, imK q) of these quaternions, with the "
                        + "constant coordinate 1 in front, is invertible. Its inverse, taken in every "
                        + "cell, yields combinations of the feature vectors of the grid configurations, "
                        + "one for each coordinate of the upper bound, and after division by "
                        + "sqrt(c(S)) these combinations are orthonormal. So every feature map has at "
                        + "least as many dimensions as the upper bound. The grid over 1, i, j, k alone "
                        + "cannot give this bound in general: for N >= 1 it has only 4^N points, fewer than the "
                        + "5^N dimensions needed when all weights are positive.")),
                    Paragraph(Text(
                        "Consequence, checked by hand and not part of the formal statement: a feature "
                        + "map of some dimension exists exactly when all weights are nonnegative. A "
                        + "feature map makes every finite Gram form of the mixture a squared norm and "
                        + "hence nonnegative, and nonnegative Gram forms force c >= 0 by the Gram "
                        + "criterion for mixtures; conversely the theorem above provides a feature "
                        + "map for nonnegative weights.")),
                    Paragraph(Text(
                        "Consistent values. The formula agrees with least dimensions proved as separate "
                        + "theorems; it is not used here to derive them. The product reading, with "
                        + "weight 1/2^N on every set, gives 5^N. The tensor reading, with weight 1/2 on "
                        + "the empty set and on the set of all cells, gives 1 + 4^N for N >= 1. The "
                        + "two-cell family with weight epsilon gives 8 at epsilon = -1, where only the "
                        + "two singletons carry weight, 17 at epsilon = 1, where only the empty set and "
                        + "the full set carry weight, and 25 = 1 + 4 + 4 + 16 strictly in between.")),
                    Paragraph(Text(
                        "Two further examples, checked by hand and not part of the formal statement. "
                        + "For three cells with weight 1/4 on the empty set and on each of the three "
                        + "two-element sets the least dimension is 1 + 3 * 16 = 49. The tensor reading "
                        + "of three cells, with weight 1/2 on the empty set and on the full set, has "
                        + "least dimension 1 + 64 = 65."))),
                DescribeRole.Theorem))));
}
