using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReading.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Inner(Formula left, Formula right) => Seq(Langle, Sp, left, Comma, Sp, right, Sp, Rangle);

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Unit { get; } = Seq(Operatorname, Grp(F.Id("unitary")), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula FinN { get; } = Seq(Operatorname, Grp(F.Id("Fin")), Sp, N);

    private static Formula Cells { get; } = Seq(FinN, Sp, To, Sp, Unit);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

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

    private static Formula GramSum(Formula coefficient, Formula point, Formula kernel) => Seq(
        Subscript(Sum, F.Id("i")), Subscript(Sum, F.Id("j")), Sp,
        Subscript(coefficient, F.Id("i")), Subscript(coefficient, F.Id("j")), Sp,
        kernel, Pair(Subscript(point, F.Id("i")), Subscript(point, F.Id("j"))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Marginal readings of N unit-quaternion cells: the expansion in the 2^N flip configurations "
        + "and the least value.",
        H("Marginal readings of quaternion cells"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading"),
                DeclarationHandle.Create(Prefix + "IsMarginalReading"),
                H("Marginal reading of N cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Kappa, Pair(Seq(F.Id("g"), Sp, X, Sp, F.Id("h")), Seq(F.Id("g"), Sp, Y, Sp, F.Id("h"))),
                    Sp, Eq, Sp, Kappa, Pair(X, Y), Comma, Quad, Sp,
                    D(0), Sp, Le, Sp, GramSum(F.Id("c"), F.Id("p"), Kappa), Comma, Quad, Sp,
                    Kappa, Pair(D(1), Update(D(1), F.Id("v"))), Sp, Eq, Sp,
                    Single(D(1), F.Id("v")), Comma, Quad, Sp,
                    Single(F.Id("u"), F.Id("v")), Sp, Eq, Sp,
                    Fraction(Seq(D(1), Sp, Plus, Sp, Inner(F.Id("u"), F.Id("v"))), D(2))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A configuration assigns a unit quaternion to each of N cells. A marginal reading "
                        + "is a real function kappa of two configurations with three properties. Its value "
                        + "does not change when both configurations are multiplied cellwise by the same "
                        + "configuration g on the left and the same configuration h on the right. Every "
                        + "finite Gram form sum_i sum_j c_i c_j kappa(p_i, p_j), for any number of points "
                        + "p_i and real coefficients c_i, is nonnegative. At the base point, the "
                        + "configuration 1 and the configuration 1[a -> v] that is v in cell a and 1 "
                        + "elsewhere read as the single-cell reading k(1, v), where "
                        + "k(u, v) = (1 + inner(u, v))/2. With translation invariance this base-point "
                        + "condition gives the same identity for any two configurations that differ in "
                        + "one cell only, as the theorem below states.")),
                    Paragraph(Text(
                        "Invariance on both sides is needed. For N = 2 the function "
                        + "1/4 + (inner(x_1, y_1) + inner(x_2, y_2))/4 + inner(x_1 x_2^(-1), y_1 y_2^(-1))/4 "
                        + "is invariant under left translation, has nonnegative Gram forms and satisfies "
                        + "the base-point condition, but it is not invariant under right translation and "
                        + "is not one of the classified readings. With inner(x_1^(-1) x_2, y_1^(-1) y_2)/4 "
                        + "as last term the roles of left and right are exchanged. These examples are "
                        + "checked by hand and are not part of the formal statements."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-marginal-update"),
                DeclarationHandle.Create(Prefix + "marginal_update"),
                H("Configurations that differ in one cell"),
                StatementSource.FromAuthor(Disp(Seq(
                    Marginal(Kappa), Sp, Implies, Sp,
                    Forall, Sp, Cell, Sp, InMacro, Sp, FinN, Comma, Esc,
                    Forall, Sp, X, Colon, Cells, Comma, Esc,
                    Forall, Sp, F.Id("u"), Comma, Sp, F.Id("v"), Sp, InMacro, Sp, Unit, Comma, Esc,
                    Kappa, Pair(Update(X, F.Id("u")), Update(X, F.Id("v"))), Sp, Eq, Sp,
                    Single(F.Id("u"), F.Id("v"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a marginal reading, two configurations that agree outside cell a and take the "
                    + "values u and v in cell a read as k(u, v), whatever the common values of the other "
                    + "cells. Translate both configurations on the left by the inverse of x[a -> u]: "
                    + "they become 1 and 1[a -> u^(-1) v]. The base-point condition gives "
                    + "k(1, u^(-1) v), which equals k(u, v) because left multiplication by a unit "
                    + "quaternion preserves the overlap."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-flip"),
                DeclarationHandle.Create(Prefix + "signFlip"),
                H("Flip configuration of a set of cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Subscript(Flip(A), Cell), Sp, Eq, Sp,
                    Begin, Grp(F.Id("cases")),
                    Minus, D(1), Sp, Amp, Sp, Cell, Sp, InMacro, Sp, A, Comma, RowBreak,
                    D(1), Sp, Amp, Sp, Cell, Sp, InMacro, Sp, FinN, Sp, Setminus, Sp, A,
                    End, Grp(F.Id("cases"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a set A of cells the flip configuration is the unit quaternion -1 on the cells "
                    + "of A and 1 on the other cells. There are 2^N flip configurations."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-gram-fintype"),
                DeclarationHandle.Create(Prefix + "gram_nonneg_of_fintype"),
                H("Gram forms indexed by a finite type"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Forall, Sp, F.Id("p"), Colon, Operatorname, Grp(F.Id("Fin")), Sp, F.Id("n"), Sp, To, Sp,
                    F.Id("X"), Comma, Esc,
                    Forall, Sp, F.Id("c"), Colon, Operatorname, Grp(F.Id("Fin")), Sp, F.Id("n"), Sp, To, Sp,
                    Reals, Comma, Esc,
                    D(0), Sp, Le, Sp, GramSum(F.Id("c"), F.Id("p"), F.Id("K")), Close, Sp, Implies, Sp,
                    Forall, Sp, F.Id("p"), Colon, Iota, Sp, To, Sp, F.Id("X"), Comma, Esc,
                    Forall, Sp, F.Id("c"), Colon, Iota, Sp, To, Sp, Reals, Comma, Esc,
                    D(0), Sp, Le, Sp,
                    Subscript(Sum, Seq(F.Id("i"), Sp, InMacro, Sp, Iota)),
                    Subscript(Sum, Seq(F.Id("j"), Sp, InMacro, Sp, Iota)), Sp,
                    Subscript(F.Id("c"), F.Id("i")), Subscript(F.Id("c"), F.Id("j")), Sp,
                    F.Id("K"), Pair(Subscript(F.Id("p"), F.Id("i")), Subscript(F.Id("p"), F.Id("j")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let K be a real kernel on an arbitrary type X and let iota be a finite type. If "
                    + "every Gram form of K indexed by {0, ..., n - 1} is nonnegative, then so is every "
                    + "Gram form of K indexed by iota. The proof enumerates iota by an equivalence "
                    + "with {0, ..., n - 1}, where n is the number of elements of iota, and reindexes "
                    + "both sums. This lets the Gram condition of a marginal reading be applied to "
                    + "points indexed by the sets of cells."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-symmetry"),
                DeclarationHandle.Create(Prefix + "symm"),
                H("Symmetry of a marginal reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    Marginal(Kappa), Sp, Implies, Sp,
                    Forall, Sp, X, Comma, Sp, Y, Colon, Cells, Comma, Esc,
                    Kappa, Pair(X, Y), Sp, Eq, Sp, Kappa, Pair(Y, X)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A marginal reading does not change when its two configurations are exchanged. "
                        + "By left translation kappa(x, y) = kappa(1, q) with q = x^(-1) y, and "
                        + "kappa(y, x) = kappa(1, q^(-1)). In every cell the unit quaternion q_a and its "
                        + "inverse have the same real part, so they are conjugate by a unit quaternion "
                        + "w_a. Translation on both sides shows that kappa(1, q) does not change when q is "
                        + "conjugated cellwise by w. The proof uses only the invariance under two-sided "
                        + "translation, not the Gram forms or the base-point condition.")),
                    Paragraph(Text(
                        "Invariance on the left alone does not give symmetry. For one cell, let f(x, y) be "
                        + "the i-component of x^(-1) y. It is invariant under left translation, and "
                        + "f(y, x) = -f(x, y), with f(1, i) = 1. This example is checked by hand and is not "
                        + "part of the formal statements."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-flip-expansion"),
                DeclarationHandle.Create(Prefix + "eq_sum_flip"),
                H("Expansion in the flip configurations"),
                StatementSource.FromAuthor(Disp(Seq(
                    Marginal(Kappa), Sp, Implies, Sp,
                    Forall, Sp, X, Comma, Sp, Y, Colon, Cells, Comma, Esc,
                    Kappa, Pair(X, Y), Sp, Eq, Sp,
                    Subscript(Sum, Seq(A, Sp, Subseteq, Sp, FinN)), Sp,
                    Kappa, Pair(D(1), Flip(A)), Sp,
                    Subscript(Prod, Seq(Cell, Sp, InMacro, Sp, FinN)), Sp,
                    Begin, Grp(F.Id("cases")),
                    D(1), Sp, Minus, Sp, Single(Subscript(X, Cell), Subscript(Y, Cell)), Sp, Amp, Sp,
                    Cell, Sp, InMacro, Sp, A, Comma, RowBreak,
                    Single(Subscript(X, Cell), Subscript(Y, Cell)), Sp, Amp, Sp,
                    Cell, Sp, InMacro, Sp, FinN, Sp, Setminus, Sp, A,
                    End, Grp(F.Id("cases"))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A marginal reading of two configurations x and y is the mixture of its 2^N "
                        + "values kappa(1, signFlip(A)), with the weight of A equal to the product of "
                        + "1 - k(x_a, y_a) over the cells a of A and k(x_a, y_a) over the other cells. "
                        + "The weights are nonnegative and sum to one, so the reading is a convex "
                        + "combination of its flip values.")),
                    Paragraph(Text(
                        "By translation invariance kappa(x, y) depends only on q = x^(-1) y and is "
                        + "invariant under cellwise conjugation of q. Fix all cells but one cell a. The "
                        + "section of kappa in cell a, together with the marginal condition in that "
                        + "cell, is a one-point extension of the single-cell reading, hence affine in the "
                        + "quaternion coordinates of q_a. Invariance under conjugation leaves only the "
                        + "real part r of q_a, which gives "
                        + "kappa(1, q) = k kappa(1, q[a -> 1]) + (1 - k) kappa(1, q[a -> -1]) with "
                        + "k = (1 + r)/2. Applying this cell after cell gives the expansion over the flip "
                        + "configurations."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-least-value"),
                DeclarationHandle.Create(Prefix + "isLeast"),
                H("Least value of a marginal reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    Marginal(Kappa), Sp, Implies, Sp,
                    Operatorname, Grp(F.Id("IsLeast")), Sp,
                    OpenBrace, Kappa, Pair(X, Y), Sp, Mid, Sp, X, Comma, Sp, Y, Colon, Cells, CloseBrace, Sp,
                    Subscript(Min, Seq(A, Sp, Subseteq, Sp, FinN)), Sp, Kappa, Pair(D(1), Flip(A))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The set of all values of a marginal reading has a least element, the least of "
                    + "the 2^N values kappa(1, signFlip(A)). It is attained at the pair (1, signFlip(A)) of a "
                    + "minimizing set A. Every other value is at least as large because it is a "
                    + "convex combination of the flip values by the expansion above. No hypothesis on "
                    + "N is needed: for N = 0 there is one configuration and one flip value."))),
                DescribeRole.Theorem))));
}
