using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class IteratedTwoCellReadingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Unit { get; } = Seq(Operatorname, Grp(F.Id("unitary")), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula FinN { get; } = Seq(Operatorname, Grp(F.Id("Fin")), Sp, N);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula S { get; } = F.Id("S");

    private static Formula J { get; } = F.Id("j");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula Sigma { get; } = SigmaLower;

    private static Formula Configs(Formula cells) => Seq(cells, Sp, To, Sp, Unit);

    private static Formula Rule(Formula left, Formula right) =>
        Seq(Subscript(F.Id("F"), Varepsilon), Pair(left, right));

    private static Formula Iterated(Formula cells) =>
        Subscript(Superscript(Kappa, Seq(Open, cells, Close)), Varepsilon);

    private static Formula Weight(Formula set) =>
        Seq(Subscript(Superscript(F.Id("w"), Seq(Open, N, Close)), Varepsilon), Open, set, Close);

    private static Formula Single(Formula left, Formula right) => Seq(F.Id("k"), Pair(left, right));

    private static Formula CellReading { get; } = Single(Subscript(X, Cell), Subscript(Y, Cell));

    private static Formula Marginal(Formula kappa) =>
        Seq(Operatorname, Grp(F.Id("IsMarginalReading")), Open, kappa, Close);

    private static Formula Ratio { get; } = Fraction(Seq(D(1), Sp, Minus, Sp, Varepsilon), D(2));

    private static Formula OneMinus(Formula value) => Seq(Open, D(1), Sp, Minus, Sp, value, Close);

    private static Formula OnePlus(Formula value) => Seq(Open, D(1), Sp, Plus, Sp, value, Close);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula Ellipsis { get; } = Seq(Dot, Dot, Dot);

    private static Formula SumFromOne { get; } =
        Seq(Subscript(Sum, Seq(J, Sp, Eq, Sp, D(1), Comma, Sp, Ellipsis, Comma, Sp, N, Sp, Minus, Sp, D(1))), Sp,
            Superscript(Seq(Open, Ratio, Close), J));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Folding the two-cell rule a b + epsilon (1 - a)(1 - b) over the single-cell readings of N unit-quaternion "
        + "cells gives a marginal reading for every number of cells exactly when 0 <= epsilon <= 1.",
        H("Repeated use of the two-cell rule"),
        Blocks(
            Describe.Lean(DescribeId.Create("iterated-two-cell-rule"),
                DeclarationHandle.Create(Prefix + "twoCellRule"),
                H("Two-cell rule on reading values"),
                StatementSource.FromAuthor(Disp(Seq(
                    Rule(F.Id("a"), F.Id("b")), Sp, Eq, Sp, F.Id("a"), Sp, F.Id("b"), Sp, Plus, Sp,
                    Varepsilon, Sp, OneMinus(F.Id("a")), OneMinus(F.Id("b"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The joint reading of two cells with parameter epsilon depends on the two configurations "
                    + "only through the two single-cell readings a and b. The two-cell rule is that dependence, "
                    + "taken as an operation F_epsilon on real reading values. It is commutative, it has the "
                    + "value one as a neutral element because F_epsilon(1, b) = b, and it is associative. The "
                    + "affine map g(k) = k - epsilon (1 - k) satisfies g(F_epsilon(a, b)) = g(a) g(b) and "
                    + "g(1) = 1; for epsilon != -1 the map g is invertible, so F_epsilon is multiplication "
                    + "carried over by g. For epsilon = -1 the rule is a + b - 1, which is addition carried "
                    + "over by k -> k - 1. These identities are checked by hand and are not part of the "
                    + "formal statement."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("iterated-two-cell-reading"),
                DeclarationHandle.Create(Prefix + "iteratedReading"),
                H("Reading of N cells by the two-cell rule"),
                StatementSource.FromAuthor(Disp(Seq(
                    Iterated(N), Pair(X, Y), Sp, Eq, Sp, Subscript(F.Id("r"), D(0)), Comma, Quad, Sp,
                    Subscript(F.Id("r"), N), Sp, Eq, Sp, D(1), Comma, Quad, Sp,
                    Subscript(F.Id("r"), Cell), Sp, Eq, Sp,
                    Rule(CellReading, Subscript(F.Id("r"), Seq(Cell, Sp, Plus, Sp, D(1)))), Quad, Sp,
                    Open, D(0), Sp, Le, Sp, Cell, Sp, Lt, Sp, N, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For configurations x and y of N unit-quaternion cells, numbered 0 to N - 1, the reading "
                    + "is the right fold of the two-cell rule over the list of single-cell readings "
                    + "k(x_a, y_a) = (1 + inner(x_a, y_a))/2, starting from the value one: the last cell is "
                    + "combined with one, the cell before it with that result, and so on down to cell 0. "
                    + "For no cells the reading is the constant one, and for one cell it is the single-cell "
                    + "reading of that cell."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("iterated-two-cell-weight"),
                DeclarationHandle.Create(Prefix + "iteratedWeight"),
                H("Weights of the reading of N cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Weight(Emptyset), Sp, Eq, Sp, D(1), Sp, Minus, Sp,
                    Fraction(D(1), D(2)), Sp, Subscript(Sum, Seq(J, Sp, Eq, Sp, D(0))), Caret,
                    Grp(Seq(N, Sp, Minus, Sp, D(1))), Sp, Superscript(Seq(Open, Ratio, Close), J), Comma, Quad, Sp,
                    Weight(S), Sp, Eq, Sp,
                    Fraction(Seq(Superscript(OneMinus(Varepsilon), Seq(N, Sp, Minus, Sp, Card(S))), Sp,
                            Superscript(OnePlus(Varepsilon), Seq(Card(S), Sp, Minus, Sp, D(1)))),
                        Superscript(D(2), N)), Quad, Sp,
                    Open, S, Sp, Neq, Sp, Emptyset, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The weights on the sets S of cells are polynomials in epsilon; no division by 1 + epsilon "
                    + "occurs. With t = (1 - epsilon)/2 the weight of the empty set is 1 for N = 0 and "
                    + "(1 - t - t^2 - ... - t^(N-1))/2 for N >= 1, and a nonempty set S has the weight "
                    + "(1 - epsilon)^(N - |S|) (1 + epsilon)^(|S| - 1) / 2^N."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("iterated-two-cell-reading-order"),
                DeclarationHandle.Create(Prefix + "iteratedReading_comp_perm"),
                H("The order of the cells does not matter"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Forall, Sp, Varepsilon, Sp, InMacro, Sp, Reals, Comma, Esc,
                    Forall, Sp, Sigma, Sp, InMacro, Sp, Seq(Operatorname, Grp(F.Id("Perm")), Open, FinN, Close),
                    Comma, Esc,
                    Forall, Sp, X, Comma, Sp, Y, Colon, Configs(FinN), Comma, Esc,
                    Iterated(N), Pair(Seq(X, Sp, Circ, Sp, Sigma), Seq(Y, Sp, Circ, Sp, Sigma)), Sp, Eq, Sp,
                    Iterated(N), Pair(X, Y)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Renumbering the cells by a permutation sigma does not change the reading. The two-cell "
                    + "rule is commutative and associative, so it is left commutative, "
                    + "F_epsilon(a, F_epsilon(b, c)) = F_epsilon(b, F_epsilon(a, c)), and a right fold of a "
                    + "left commutative operation does not change when the list is permuted. Through "
                    + "g(k) = k - epsilon (1 - k) this is the fact that a product of numbers does not depend "
                    + "on their order."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("iterated-two-cell-reading-two-cells"),
                DeclarationHandle.Create(Prefix + "iteratedReading_two"),
                H("Two cells give the joint reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Varepsilon, Sp, InMacro, Sp, Reals, Comma, Esc,
                    Forall, Sp, X, Comma, Sp, Y, Colon, Configs(Seq(Operatorname, Grp(F.Id("Fin")), Sp, D(2))),
                    Comma, Esc,
                    Iterated(D(2)), Pair(X, Y), Sp, Eq, Sp,
                    Subscript(Kappa, Varepsilon), Pair(Pair(Subscript(X, D(0)), Subscript(X, D(1))),
                        Pair(Subscript(Y, D(0)), Subscript(Y, D(1))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For two cells the fold is F_epsilon(k(x_0, y_0), F_epsilon(k(x_1, y_1), 1)) = "
                    + "F_epsilon(k(x_0, y_0), k(x_1, y_1)), which is the joint reading kappa_epsilon of the "
                    + "pairs (x_0, x_1) and (y_0, y_1) with the same parameter epsilon."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("iterated-two-cell-reading-closed-form"),
                DeclarationHandle.Create(Prefix + "iteratedReading_eq_div"),
                H("Closed form for epsilon different from -1"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Forall, Sp, Varepsilon, Sp, InMacro, Sp, Reals, Comma, Esc,
                    Varepsilon, Sp, Neq, Sp, Minus, D(1), Sp, Implies, Sp,
                    Forall, Sp, X, Comma, Sp, Y, Colon, Configs(FinN), Comma, Esc,
                    Iterated(N), Pair(X, Y), Sp, Eq, Sp,
                    Fraction(Seq(Varepsilon, Sp, Plus, Sp, Subscript(Prod, Seq(Cell, Sp, InMacro, Sp, FinN)), Sp,
                            Open, CellReading, Sp, Minus, Sp, Varepsilon, Sp, OneMinus(CellReading), Close),
                        Seq(D(1), Sp, Plus, Sp, Varepsilon))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The map g(k) = k - epsilon (1 - k) = (1 + epsilon) k - epsilon turns the two-cell rule "
                        + "into multiplication and sends the starting value one to one. Applied to the fold it "
                        + "gives g(reading) = product over the cells of g(k(x_a, y_a)), and solving "
                        + "(1 + epsilon) reading - epsilon = product for the reading gives the formula. The "
                        + "hypothesis epsilon != -1 is necessary: for epsilon = -1 the map g is the constant "
                        + "one, and at x = y the left side is one while the right side divides by zero, which "
                        + "Lean evaluates as zero.")),
                    Paragraph(Text(
                        "With q = -epsilon the formula reads (epsilon * 1 + product of (k_a + q (1 - k_a))) / "
                        + "(1 + epsilon). This is the mixture of the constant reading one and the reading of "
                        + "independent cells, each cell read by k + q (1 - k), with the weights "
                        + "epsilon/(1 + epsilon) and 1/(1 + epsilon), which add up to one. Both weights are "
                        + "nonnegative exactly when epsilon >= 0. This rewriting is checked by hand and is not "
                        + "part of the formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("iterated-two-cell-reading-mixture"),
                DeclarationHandle.Create(Prefix + "iteratedReading_eq_mixture"),
                H("Mixture expansion for every epsilon"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Forall, Sp, Varepsilon, Sp, InMacro, Sp, Reals, Comma, Esc,
                    Iterated(N), Sp, Eq, Sp,
                    Subscript(Seq(Operatorname, Grp(F.Id("mixture"))),
                        Subscript(Superscript(F.Id("w"), Seq(Open, N, Close)), Varepsilon))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every parameter, including epsilon = -1, the reading of N cells is the mixture of "
                    + "products of cell overlaps with the weights w^(N)_epsilon: the sum over the sets S of "
                    + "cells of w^(N)_epsilon(S) times the product of inner(x_a, y_a) over the cells a of S. "
                    + "For epsilon != -1 write g(k(x_a, y_a)) = (1 + epsilon)/2 inner(x_a, y_a) + "
                    + "(1 - epsilon)/2 and expand the product in the closed form over the sets of cells; "
                    + "multiplying the weights by 1 + epsilon gives exactly the coefficients of that expansion, "
                    + "with epsilon added on the empty set. "
                    + "Both sides are continuous in epsilon, so the identity extends to epsilon = -1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("iterated-two-cell-reading-fixed-cells"),
                DeclarationHandle.Create(Prefix + "isMarginalReading_iteratedReading_iff"),
                H("When the reading of N cells is a marginal reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Varepsilon, Sp, InMacro, Sp, Reals, Comma, Esc,
                    Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Marginal(Iterated(N)), Sp, Iff, Sp,
                    N, Sp, Le, Sp, D(1), Sp, Lor, Sp,
                    Open, Varepsilon, Sp, Le, Sp, D(1), Sp, Land, Sp, SumFromOne, Sp, Le, Sp, D(1), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "By the mixture expansion and the classification of the marginal readings, the reading "
                        + "of N cells is a marginal reading exactly when all the weights w^(N)_epsilon(S) are "
                        + "nonnegative: translation invariance and the base-point condition hold for every "
                        + "epsilon, and the Gram forms of a mixture are nonnegative exactly when its weights "
                        + "are. With t = (1 - epsilon)/2 the weight of the empty set for N >= 1 is "
                        + "(1 - t - t^2 - ... - t^(N-1))/2, which is the reason for the sum in the criterion.")),
                    Paragraph(Text(
                        "For N <= 1 the weights are 1 on the empty set of zero cells, and 1/2 and 1/2 for one "
                        + "cell, so the reading is a marginal reading for every epsilon. For N >= 2 the set of "
                        + "two cells has weight (1 - epsilon)^(N-2) (1 + epsilon) / 2^N and the set of N - 1 "
                        + "cells has weight (1 - epsilon) (1 + epsilon)^(N-2) / 2^N; their signs force "
                        + "-1 <= epsilon <= 1, and the empty set gives t + ... + t^(N-1) <= 1. Conversely, if "
                        + "epsilon <= 1 then t >= 0, the sum is at least t, so the sum bound gives t <= 1, that "
                        + "is epsilon >= -1, and then every weight is nonnegative.")),
                    Paragraph(Text(
                        "For N = 2 the condition is -1 <= epsilon <= 1, the range of the joint readings of two "
                        + "cells. For N = 3 it is epsilon <= 1 and t + t^2 <= 1, that is "
                        + "2 - sqrt(5) <= epsilon <= 1. For epsilon = -1 one has t = 1 and the sum is N - 1, so "
                        + "the reading is a marginal reading exactly for N <= 2. The conversions for N = 3 and "
                        + "epsilon = -1 are checked by hand and are not part of the formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("iterated-two-cell-reading-all-cells"),
                DeclarationHandle.Create(Prefix + "forall_isMarginalReading_iteratedReading_iff"),
                H("Marginal readings for every number of cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Varepsilon, Sp, InMacro, Sp, Reals, Comma, Esc,
                    Open, Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp, Marginal(Iterated(N)), Close, Sp,
                    Iff, Sp, D(0), Sp, Le, Sp, Varepsilon, Sp, Land, Sp, Varepsilon, Sp, Le, Sp, D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The readings of all numbers of cells are marginal readings exactly when "
                    + "0 <= epsilon <= 1. For 0 <= epsilon <= 1 one has 0 <= t <= 1/2 with t = (1 - epsilon)/2, "
                    + "and the geometric sum t + ... + t^(N-1) is at most t/(1 - t) <= 1. For -1 < epsilon < 0 "
                    + "one has 1/2 < t < 1 and the sums t + ... + t^(N-1) increase to t/(1 - t) > 1, so they "
                    + "exceed one for large N. For epsilon = -1 the criterion fails at three cells, and for "
                    + "epsilon outside [-1, 1] it already fails at two cells."))),
                DescribeRole.Theorem))));
}
