using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingFlipsAndZerosDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingFlipsAndZeros.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Unit { get; } = Seq(Op("unitary"), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula FinN { get; } = Seq(Op("Fin"), Sp, N);

    private static Formula Cells { get; } = Seq(FinN, Sp, To, Sp, Unit);

    private static Formula Weights { get; } =
        Seq(Superscript(D(2), FinN), Sp, To, Sp, Mathbb, Grp(F.Id("R")));

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula C { get; } = F.Id("c");

    private static Formula S { get; } = F.Id("S");

    private static Formula A { get; } = F.Id("A");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula Flipped { get; } = Seq(X, Sp, Cdot, Sp, Op("signFlip"), Open, A, Close);

    private static Formula MeetSign { get; } =
        Superscript(Seq(Open, Minus, D(1), Close),
            Card(Seq(OpenBrace, Cell, Sp, InMacro, Sp, S, Sp, Mid, Sp, Cell, Sp, InMacro, Sp, A, CloseBrace)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The value of a mixture of cell overlaps at a configuration and a flip of it, and the pairs of "
        + "configurations at which the tensor reading of N cells is zero.",
        H("Flipped configurations and the zeros of the tensor reading"),
        Blocks(
            Describe.Lean(DescribeId.Create("flips-and-zeros-mixture-flip"),
                DeclarationHandle.Create(Prefix + "mixture_mul_signFlip"),
                H("Value of a mixture at a flipped configuration"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, C, Colon, Weights, Comma, Esc,
                    Forall, Sp, X, Colon, Cells, Comma, Esc,
                    Forall, Sp, A, Sp, Subseteq, Sp, FinN, Comma, Esc,
                    Subscript(Op("mixture"), C), Pair(X, Flipped), Sp, Eq, Sp,
                    Subscript(Sum, Seq(S, Sp, Subseteq, Sp, FinN)), Sp,
                    C, Open, S, Close, Sp, MeetSign))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A configuration assigns a unit quaternion to each of N cells. For real weights c "
                        + "on the sets of cells, mixture_c(x, y) is the sum over all sets S of c(S) times "
                        + "the product over the cells a of S of inner(x_a, y_a). The configuration "
                        + "signFlip(A) is -1 on the cells of A and 1 on the other cells, so "
                        + "x signFlip(A) is x with the sign changed in the cells of A.")),
                    Paragraph(Text(
                        "The value at x and x signFlip(A) is the sum of the weights with the signs "
                        + "(-1)^|S cap A|. It does not depend on x, and no condition on the weights is "
                        + "needed. This is a direct consequence of two known facts: the mixture does not "
                        + "change when both configurations are multiplied on the left by the same "
                        + "configuration, so x can be replaced by the configuration of ones, and there "
                        + "the value is known."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("flips-and-zeros-tensor-zero-set"),
                DeclarationHandle.Create(Prefix + "tensorReading_eq_zero_iff"),
                H("Zeros of the tensor reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, X, Comma, Sp, Y, Colon, Cells, Comma, Esc,
                    Subscript(Tau, N), Pair(X, Y), Sp, Eq, Sp, D(0), Sp, Iff, Sp,
                    Exists, Sp, A, Sp, Subseteq, Sp, FinN, Comma, Esc,
                    Op("Odd"), Open, Card(A), Close, Sp, Land, Sp,
                    Y, Sp, Eq, Sp, Flipped))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The tensor reading tau_N(x, y) is (1 + P)/2, where P is the product over all "
                        + "cells a of inner(x_a, y_a). It is zero exactly when y is obtained from x by "
                        + "changing the sign in an odd number of cells.")),
                    Paragraph(Text(
                        "The product P is the mixture whose only nonzero weight is one, on the set of all "
                        + "cells. By the theorem above its value at x and x signFlip(A) is (-1)^|A|, so "
                        + "the reading of this pair is zero exactly when |A| is odd. Conversely, let the "
                        + "reading of x and y be zero. Then P = -1, so there is at least one cell, since "
                        + "the empty product is one. Change the sign of y in one cell. The product becomes "
                        + "one, and the known description of the pairs at which a mixture with nonnegative "
                        + "weights of total one has the value one shows that the changed y is x or -x in "
                        + "every cell. Hence y_a is x_a or -x_a for every cell a, and y = x signFlip(A) "
                        + "for the set A of cells in which y and x differ. By the first step |A| is odd.")),
                    Paragraph(Text(
                        "The statement holds for every N. For N = 0 both sides are false: the reading is "
                        + "one, and the only set of cells is empty. For N >= 1 the set A is determined by "
                        + "x and y, because a unit quaternion differs from its negative; so every "
                        + "configuration x has exactly 2^(N-1) configurations y of reading zero. For N = 1 "
                        + "this is -x, and for N = 2 these are (-x_1, x_2) and (x_1, -x_2). These cases "
                        + "and the count are checked by hand and are not part of the formal statement."))),
                DescribeRole.Theorem))));
}
