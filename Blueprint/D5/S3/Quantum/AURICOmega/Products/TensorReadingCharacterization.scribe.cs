using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class TensorReadingCharacterizationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/TensorReadingCharacterization.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula FinN { get; } = Seq(Operatorname, Grp(F.Id("Fin")), Sp, N);

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula A { get; } = F.Id("A");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula Single(Formula left, Formula right) => Seq(F.Id("k"), Pair(left, right));

    private static Formula Flip(Formula set) =>
        Seq(Operatorname, Grp(F.Id("signFlip")), Open, set, Close);

    private static Formula Marginal(Formula reading) =>
        Seq(Operatorname, Grp(F.Id("IsMarginalReading")), Open, reading, Close);

    private static Formula Update(Formula configuration, Formula value) =>
        Seq(configuration, OpenBracket, Cell, Sp, Mapsto, Sp, value, CloseBracket);

    private static Formula Point(Formula index) => Subscript(F.Id("p"), index);

    private static Formula Coefficient(Formula index) => Subscript(F.Id("c"), index);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For N >= 1 cells the tensor reading is characterized among the functions of two "
        + "configurations by translation invariance, the base-point condition and nonnegative Gram "
        + "forms of 2 kappa - 1, and among the marginal readings by the sum of its flip values.",
        H("Characterizations of the tensor reading"),
        Blocks(
            Describe.Lean(DescribeId.Create("tensor-reading-characterization"),
                DeclarationHandle.Create(Prefix + "tfae_tensorReading"),
                H("Three equivalent characterizations of the tensor reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    D(1), Sp, Le, Sp, N, Sp, Implies, Sp,
                    Open,
                    Open, Forall, Sp, F.Id("g"), Comma, Sp, F.Id("h"), Comma, Sp, X, Comma, Sp, Y, Comma, Esc,
                    Kappa, Pair(Seq(F.Id("g"), Sp, X, Sp, F.Id("h")), Seq(F.Id("g"), Sp, Y, Sp, F.Id("h"))),
                    Sp, Eq, Sp, Kappa, Pair(X, Y), Close, Sp, Land, Sp,
                    Open, Forall, Sp, Cell, Comma, Sp, F.Id("v"), Comma, Esc,
                    Kappa, Pair(D(1), Update(D(1), F.Id("v"))), Sp, Eq, Sp, Single(D(1), F.Id("v")), Close,
                    Sp, Land, Sp,
                    Open, Forall, Sp, F.Id("n"), Comma, Sp, F.Id("p"), Comma, Sp, F.Id("c"), Comma, Esc,
                    D(0), Sp, Le, Sp, Subscript(Sum, F.Id("i")), Subscript(Sum, F.Id("j")), Sp,
                    Coefficient(F.Id("i")), Coefficient(F.Id("j")), Sp,
                    Open, D(2), Kappa, Pair(Point(F.Id("i")), Point(F.Id("j"))), Sp, Minus, Sp, D(1), Close, Close,
                    Close, Sp, Iff, Sp,
                    Open, Marginal(Kappa), Sp, Land, Sp,
                    Superscript(D(2), N), Sp, Le, Sp, D(2), Sp,
                    Subscript(Sum, Seq(A, Sp, Subseteq, Sp, FinN)), Sp, Kappa, Pair(D(1), Flip(A)),
                    Close, Sp, Iff, Sp,
                    Kappa, Sp, Eq, Sp, Subscript(Tau, N)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let N >= 1 and let kappa be a real function of two configurations of N "
                        + "unit-quaternion cells. The following are equivalent. First: kappa is "
                        + "invariant under cellwise two-sided translation, for all g, h, x, y; it "
                        + "satisfies the base-point condition kappa(1, 1[a -> v]) = k(1, v) for every "
                        + "cell a and every unit quaternion v, where k(u, v) = (1 + inner(u, v))/2; and "
                        + "every finite Gram form of 2 kappa - 1, for any number of points p_i and real "
                        + "coefficients c_i, is nonnegative; the Gram forms of kappa itself are not "
                        + "assumed. Second: kappa is a marginal reading and the mean of its 2^N flip "
                        + "values kappa(1, signFlip(A)) is at least 1/2. Third: "
                        + "kappa is the tensor reading tau_N(x, y) = (1 + prod_a inner(x_a, y_a))/2.")),
                    Paragraph(Text(
                        "The tensor reading satisfies the first condition because 2 tau_N - 1 is the "
                        + "product of the cell overlaps, whose Gram forms are nonnegative. The first "
                        + "condition gives a marginal reading, since kappa is the mean of 2 kappa - 1 and "
                        + "the constant one, so its Gram form is half the Gram form of 2 kappa - 1 plus "
                        + "half the square of the sum of the coefficients. A marginal reading is the "
                        + "mixture of a unique fair law c, and the mean of its flip values is "
                        + "c(empty set). For N >= 1 this mean is at most 1/2 for every marginal reading, "
                        + "because the empty set is one of the sets that miss a given cell, and those "
                        + "carry total weight 1/2; the second condition says that the mean attains this "
                        + "bound. The bound is argued here and is not a separate formal statement. "
                        + "Nonnegativity of the Gram forms of 2 kappa - 1 at the flip "
                        + "configurations gives c(empty set) >= 1/2, so the first condition implies the "
                        + "second. When the empty set has weight 1/2, every other set that misses a "
                        + "cell has weight zero. With N >= 1 the only remaining set is the set of all "
                        + "cells, of weight 1/2, which is the law of the tensor reading.")),
                    Paragraph(Text(
                        "The Gram condition cannot be dropped from the first characterization: for "
                        + "N = 2 the two-cell reading with parameter 2 is invariant and satisfies the "
                        + "base-point condition, but it is not the tensor reading. The bound N >= 1 is "
                        + "needed: for N = 0 every constant at least 1/2, such as 3/4, satisfies the "
                        + "first two conditions, while the tensor reading of zero cells is the constant "
                        + "1."))),
                DescribeRole.Theorem))));
}
