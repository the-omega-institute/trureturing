using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class TensorReadingFeatureRankDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/TensorReadingFeatureRank.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Inner(Formula left, Formula right) => Seq(Langle, Sp, left, Comma, Sp, right, Sp, Rangle);

    private static Formula Unit { get; } = Seq(Operatorname, Grp(F.Id("unitary")), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula Cells { get; } =
        Seq(Operatorname, Grp(F.Id("Fin")), Sp, F.Id("N"), Sp, To, Sp, Unit);

    private static Formula N { get; } = F.Id("N");

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula Reading(Formula left, Formula right) =>
        Seq(Subscript(Tau, N), Pair(left, right));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tensor reading of N unit-quaternion cells and its least feature dimension one plus four to the N.",
        H("Feature dimension of the tensor reading of quaternion cells"),
        Blocks(
            Describe.Lean(DescribeId.Create("tensor-reading"),
                DeclarationHandle.Create(Prefix + "tensorReading"),
                H("Tensor reading of N cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Reading(X, Y), Sp, Eq, Sp,
                    Frac, Grp(Seq(D(1), Sp, Plus, Sp,
                        Subscript(Prod, Seq(F.Id("a"), Sp, InMacro, Sp, Operatorname, Grp(F.Id("Fin")), Sp, N)),
                        Inner(Subscript(X, F.Id("a")), Subscript(Y, F.Id("a"))))), Grp(D(2)), Comma, Quad, Sp,
                    X, Comma, Sp, Y, Colon, Cells))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A configuration assigns a unit quaternion to each of N cells. The tensor reading of "
                    + "two configurations is one half of one plus the product of the N cellwise "
                    + "overlaps. It is the reading (1 + inner(X, Y))/2 of the unit tensors "
                    + "X = x_1 tensor ... tensor x_N and Y = y_1 tensor ... tensor y_N; for N = 2 it is "
                    + "the two-cell joint reading at weight one."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("tensor-reading-feature-rank"),
                DeclarationHandle.Create(Prefix + "tensorReading_least_feature_rank"),
                H("Least feature dimension of the tensor reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    D(1), Sp, Le, Sp, N, Sp, Implies, Sp,
                    Operatorname, Grp(F.Id("IsLeast")), Sp,
                    OpenBrace, F.Id("r"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Sp, Mid, Sp,
                    Exists, Sp, Varphi, Colon, Open, Cells, Close, Sp, To, Sp,
                    Superscript(Seq(Mathbb, Grp(F.Id("R"))), F.Id("r")), Comma, Esc,
                    Forall, Sp, X, Comma, Sp, Y, Colon, Cells, Comma, Esc,
                    Reading(X, Y), Sp, Eq, Sp, Inner(Seq(Varphi, Open, X, Close), Seq(Varphi, Open, Y, Close)),
                    CloseBrace, Sp, Open, D(1), Sp, Plus, Sp, Superscript(D(4), N), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For N >= 1 the least dimension of a real Euclidean space carrying a feature "
                        + "map of the tensor reading is 1 + 4^N. The upper bound uses one constant "
                        + "coordinate and the 4^N products of quaternion coordinates, one from each "
                        + "cell, all scaled by the inverse square root of 2.")),
                    Paragraph(Text(
                        "For the lower bound take the 4^N grid configurations with every cell in "
                        + "{1, i, j, k}, together with the configuration whose first cell is -1 and "
                        + "whose other cells are 1. The tensor reading equals 1 on the diagonal and "
                        + "1/2 between two distinct grid configurations; the flipped configuration "
                        + "reads 0 against the all-ones grid configuration and 1/2 against every other "
                        + "one. Any feature map sends these 1 + 4^N configurations to linearly "
                        + "independent vectors.")),
                    Paragraph(Text(
                        "The hypothesis N >= 1 cannot be dropped. For N = 0 the empty product is 1, "
                        + "the tensor reading is the constant 1, and the least feature dimension is 1, "
                        + "not 1 + 4^0 = 2."))),
                DescribeRole.Theorem))));
}
