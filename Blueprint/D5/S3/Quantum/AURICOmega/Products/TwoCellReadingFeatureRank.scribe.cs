using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class TwoCellReadingFeatureRankDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/TwoCellReadingFeatureRank.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Inner(Formula left, Formula right) => Seq(Langle, Sp, left, Comma, Sp, right, Sp, Rangle);

    private static Formula Unit { get; } = Seq(Operatorname, Grp(F.Id("unitary")), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula Space { get; } = Seq(Unit, Sp, Times, Sp, Unit);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Reading(Formula parameter, Formula left, Formula right) =>
        Seq(Subscript(Kappa, parameter), Pair(left, right));

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula FeatureEquation(Formula parameter, Formula dimension) => Seq(
        Exists, Sp, Varphi, Colon, Space, Sp, To, Sp, Superscript(Reals, dimension), Comma, Esc,
        Forall, Sp, X, Comma, Sp, Y, Sp, InMacro, Sp, Space, Comma, Esc,
        Reading(parameter, X, Y), Sp, Eq, Sp, Inner(Seq(Varphi, Open, X, Close), Seq(Varphi, Open, Y, Close)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive semidefiniteness of the two-cell joint reading and its least feature dimension for "
        + "every admissible weight.",
        H("Feature dimension of the two-cell joint reading"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-cell-reading-feature-twenty-five"),
                DeclarationHandle.Create(Prefix + "exists_feature_twentyFive"),
                H("A twenty-five dimensional feature map"),
                StatementSource.FromAuthor(Disp(Seq(
                    Minus, D(1), Sp, Le, Sp, Varepsilon, Sp, Land, Sp, Varepsilon, Sp, Le, Sp, D(1), Sp, Implies, Sp,
                    FeatureEquation(Varepsilon, D(2, 5))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For -1 <= epsilon <= 1 the joint reading is the Gram kernel of a map into "
                        + "25-dimensional real Euclidean space. By the overlap expansion the reading is "
                        + "(1 + epsilon)/4 times the constant 1 plus the product overlap "
                        + "inner(x1 tensor x2, y1 tensor y2), plus (1 - epsilon)/4 times the sum of the "
                        + "two single overlaps. The feature vector collects 1 coordinate for the "
                        + "constant, 4 coordinates for each of x1 and x2, and 16 coordinates for the "
                        + "tensor x1 tensor x2, each block scaled by the square root of its weight.")),
                    Paragraph(Text(
                        "Both weights are nonnegative exactly when -1 <= epsilon <= 1. Outside this "
                        + "range no feature map of any dimension exists, by the Gram criterion below."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-cell-reading-gram-criterion"),
                DeclarationHandle.Create(Prefix + "gram_nonneg_iff"),
                H("Gram criterion"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Forall, Sp, X, Colon, Operatorname, Grp(F.Id("Fin")), Sp, F.Id("n"), Sp, To, Sp, Space, Comma, Esc,
                    Forall, Sp, F.Id("c"), Colon, Operatorname, Grp(F.Id("Fin")), Sp, F.Id("n"), Sp, To, Sp, Reals,
                    Comma, Esc,
                    D(0), Sp, Le, Sp,
                    Subscript(Sum, F.Id("i")), Subscript(Sum, F.Id("j")), Sp,
                    Subscript(F.Id("c"), F.Id("i")), Subscript(F.Id("c"), F.Id("j")),
                    Reading(Varepsilon, Subscript(X, F.Id("i")), Subscript(X, F.Id("j"))), Close, Sp, Iff, Sp,
                    Minus, D(1), Sp, Le, Sp, Varepsilon, Sp, Land, Sp, Varepsilon, Sp, Le, Sp, D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Every finite Gram form of the joint reading is nonnegative exactly when "
                        + "-1 <= epsilon <= 1. If the weight lies in that range, the twenty-five "
                        + "dimensional feature map writes the Gram form as the squared norm of "
                        + "the sum of c_i times the feature of x_i.")),
                    Paragraph(Text(
                        "Conversely take the four sign configurations (1, 1), (1, -1), (-1, 1) and "
                        + "(-1, -1). With all coefficients equal to 1 the Gram form equals 4 (1 + epsilon), "
                        + "so epsilon >= -1. With coefficients 1, 1, -1, -1, which follow the sign of "
                        + "the first cell, the Gram form equals 4 (1 - epsilon), so epsilon <= 1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-cell-reading-feature-rank"),
                DeclarationHandle.Create(Prefix + "least_feature_rank"),
                H("Least feature dimension of the two-cell joint reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    Minus, D(1), Sp, Le, Sp, Varepsilon, Sp, Land, Sp, Varepsilon, Sp, Le, Sp, D(1), Sp, Implies, Sp,
                    Operatorname, Grp(F.Id("IsLeast")), Sp,
                    OpenBrace, F.Id("r"), Sp, InMacro, Sp, Naturals, Sp, Mid, Sp, FeatureEquation(Varepsilon, F.Id("r")),
                    CloseBrace, Sp, F.Id("d"), Open, Varepsilon, Close, Comma, Quad, Sp,
                    F.Id("d"), Open, Varepsilon, Close, Sp, Eq, Sp,
                    Begin, Grp(F.Id("cases")),
                    D(8), Sp, Amp, Sp, Varepsilon, Sp, Eq, Sp, Minus, D(1), Comma, RowBreak,
                    D(1, 7), Sp, Amp, Sp, Varepsilon, Sp, Eq, Sp, D(1), Comma, RowBreak,
                    D(2, 5), Sp, Amp, Sp, Minus, D(1), Sp, Lt, Sp, Varepsilon, Sp, Lt, Sp, D(1),
                    End, Grp(F.Id("cases"))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "On the whole range -1 <= epsilon <= 1 the least dimension of a real Euclidean "
                        + "space carrying a feature map of the joint reading is 8 at epsilon = -1, 17 at "
                        + "epsilon = 1 and 25 strictly in between. The twenty-five dimensional map above "
                        + "is the upper bound for every weight; at the two endpoints one of the two "
                        + "weights (1 + epsilon)/4 and (1 - epsilon)/4 vanishes and the corresponding "
                        + "blocks drop out.")),
                    Paragraph(Text(
                        "Interior weights. Write a quaternion q through the five coordinates "
                        + "(1, re q, imI q, imJ q, imK q). The reading is a sum over pairs (k, l) of "
                        + "these coordinates of the product of the k-th coordinates of x1 and y1 and the "
                        + "l-th coordinates of x2 and y2, with weight (1 + epsilon)/4 when k and l are "
                        + "both constant or both quaternionic and (1 - epsilon)/4 otherwise. All 25 "
                        + "weights are positive exactly when |epsilon| < 1. Sample each cell at -1, 1, "
                        + "i, j and k; the five by five coordinate matrix of these quaternions is "
                        + "invertible, so any feature map sends the twenty-five grid configurations to "
                        + "linearly independent vectors.")),
                    Paragraph(Text(
                        "Weight minus one. The reading is (inner(x1, y1) + inner(x2, y2))/2, with the "
                        + "feature vector (x1, x2) divided by the square root of 2. The six "
                        + "configurations (e, 1) and (1, e) with e in {i, j, k}, together with (1, 1) "
                        + "and (-1, 1), have an invertible Gram matrix, so eight dimensions are needed.")),
                    Paragraph(Text(
                        "Weight one. The reading is (1 + inner(x1 tensor x2, y1 tensor y2))/2, which is "
                        + "the tensor reading of two cells. The value 17 = 1 + 4^2 is the case N = 2 of "
                        + "the least feature dimension of the tensor reading and is transferred from "
                        + "that theorem rather than proved again.")),
                    Paragraph(Text(
                        "The hypothesis -1 <= epsilon <= 1 cannot be dropped: outside this range the "
                        + "Gram criterion produces a negative Gram form, so no feature map of any "
                        + "dimension exists and the set has no least element."))),
                DescribeRole.Theorem))));
}
