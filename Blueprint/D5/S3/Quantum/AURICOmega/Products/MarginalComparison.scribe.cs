using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalComparisonDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalComparison.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Call(string name, Formula argument) =>
        Seq(Operatorname, Grp(F.Id(name)), Open, argument, Close);

    private static Formula Unit { get; } = Seq(Operatorname, Grp(F.Id("unitary")), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula FinN { get; } = Seq(Operatorname, Grp(F.Id("Fin")), Sp, N);

    private static Formula Cells { get; } = Seq(FinN, Sp, To, Sp, Unit);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula C { get; } = F.Id("c");

    private static Formula S { get; } = F.Id("S");

    private static Formula A { get; } = F.Id("A");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula Structure { get; } = F.Id("C");

    private static Formula Weights { get; } =
        Seq(Superscript(D(2), FinN), Sp, To, Sp, Reals);

    private static Formula Value(Formula set) => Seq(C, Open, set, Close);

    private static Formula Flip(Formula set) =>
        Seq(Operatorname, Grp(F.Id("signFlip")), Open, set, Close);

    private static Formula Mixture { get; } =
        Subscript(Seq(Operatorname, Grp(F.Id("mixture"))), C);

    private static Formula FlipValue(Formula set) => Seq(Mixture, Pair(D(1), Flip(set)));

    private static Formula OverSets(Formula set) => Subscript(Sum, Seq(set, Sp, Subseteq, Sp, FinN));

    private static Formula ForallSets(Formula set) => Seq(Forall, Sp, set, Sp, Subseteq, Sp, FinN, Comma, Sp);

    private static Formula Single(Formula left, Formula right) => Seq(F.Id("k"), Pair(left, right));

    private static Formula WeightsNonneg { get; } =
        Seq(Open, ForallSets(S), D(0), Sp, Le, Sp, Value(S), Close);

    private static Formula FlipsNonneg { get; } =
        Seq(Open, ForallSets(A), D(0), Sp, Le, Sp, FlipValue(A), Close);

    private static Formula FlipOne { get; } =
        Seq(Open, ForallSets(A), FlipValue(A), Sp, Eq, Sp, D(1), Sp, Iff, Sp, A, Sp, Eq, Sp, Emptyset, Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A mixture of products of cell overlaps is the reading of a ternary comparison structure exactly "
        + "when its weights are nonnegative, its flip values are nonnegative and the flip value is one "
        + "only at the empty flip.",
        H("Ternary comparison structures whose reading is a mixture of cell overlaps"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-comparison-flip-expansion"),
                DeclarationHandle.Create(Prefix + "mixture_eq_sum_flip"),
                H("Expansion of a mixture in its flip values"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, C, Colon, Weights, Comma, Esc,
                    Forall, Sp, X, Comma, Sp, Y, Colon, Cells, Comma, Esc,
                    Mixture, Pair(X, Y), Sp, Eq, Sp,
                    OverSets(A), Sp, FlipValue(A), Sp,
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
                        "For all real weights c on the sets of cells, not only for fair laws, the "
                        + "mixture of two configurations x and y is the combination of its 2^N flip "
                        + "values mixture_c(1, signFlip(A)), where the coefficient of A is the product "
                        + "of 1 - k(x_a, y_a) over the cells a of A and of k(x_a, y_a) over the other "
                        + "cells, and k(u, v) = (1 + inner(u, v))/2 is the single-cell reading. These "
                        + "coefficients are nonnegative and sum to one, so the mixture is a convex "
                        + "combination of its flip values; in particular it is nonnegative whenever "
                        + "every flip value is.")),
                    Paragraph(Text(
                        "Write n_a = inner(x_a, y_a). In each cell, n_a = s_a (1 - n_a)/2 + (1 + n_a)/2 "
                        + "with s_a = -1 for a in S and s_a = 1 otherwise, and 1 = (1 - n_a)/2 + "
                        + "(1 + n_a)/2 for the cells outside S. Expanding the product over all cells "
                        + "gives the product of n_a over S as the sum over A of (-1)^|S intersect A| "
                        + "times the coefficient of A. Summing against c(S) collects the flip values."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-comparison-read-one"),
                DeclarationHandle.Create(Prefix + "mixture_eq_one_iff"),
                H("The pairs of configurations that read one"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, C, Colon, Weights, Comma, Esc,
                    WeightsNonneg, Sp, Land, Sp, OverSets(S), Sp, Value(S), Sp, Eq, Sp, D(1), Sp, Implies, Esc,
                    Forall, Sp, X, Comma, Sp, Y, Colon, Cells, Comma, Esc,
                    Mixture, Pair(X, Y), Sp, Eq, Sp, D(1), Sp, Iff, Esc,
                    Exists, Sp, A, Sp, Subseteq, Sp, FinN, Comma, Sp,
                    FlipValue(A), Sp, Eq, Sp, D(1), Sp, Land, Esc,
                    Forall, Sp, Cell, Sp, InMacro, Sp, FinN, Comma, Sp,
                    Open, Exists, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Sp,
                    Cell, Sp, InMacro, Sp, S, Sp, Land, Sp, D(0), Sp, Lt, Sp, Value(S), Close, Sp, Implies, Sp,
                    Subscript(Y, Cell), Sp, Eq, Sp, Subscript(X, Cell), Sp, Cdot, Sp, Flip(A), Open, Cell, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For nonnegative weights of total one, two configurations read one exactly when "
                        + "there is a set A of cells whose flip value is one such that, on every cell "
                        + "that lies in some set of positive weight, the second configuration is the "
                        + "first multiplied by the flip configuration of A. Cells that lie in no set "
                        + "of positive weight do not enter the mixture and are unconstrained. If every "
                        + "cell lies in a set of positive weight, as for every fair law with N >= 1, "
                        + "where the sets containing a cell have total weight 1/2, the condition reads "
                        + "y = x signFlip(A).")),
                    Paragraph(Text(
                        "The difference 1 - mixture_c(x, y) is the sum of c(S) (1 - prod_S n_a), and "
                        + "every term is nonnegative because every overlap of unit quaternions lies "
                        + "between -1 and 1. If the mixture reads one, every set S of positive weight "
                        + "has product of overlaps one, so each cell of S has overlap 1 or -1, which "
                        + "means y_a = x_a or y_a = -x_a. Let A be the set of cells with overlap -1. "
                        + "On every set of positive weight the product of overlaps is then "
                        + "(-1)^|S intersect A|, so the mixture equals the flip value of A, and that "
                        + "value is one. The same computation gives the converse.")),
                    Paragraph(Text(
                        "Both hypotheses are needed; the following examples are checked by hand and "
                        + "are not part of the formal statement. Without total one: for N = 1 and "
                        + "weight 2 on the cell, the mixture 2 n reads one at overlap n = 1/2, which "
                        + "is neither 1 nor -1. Without nonnegativity: for N = 2 and weights 1, 1 on "
                        + "the two single cells and -1 on the pair, of total one, the mixture "
                        + "n_0 + n_1 - n_0 n_1 reads one at overlaps (1, 0)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-comparison-model"),
                DeclarationHandle.Create(Prefix + "mixtureModel"),
                H("Comparison structure with a mixture as reading"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For weights c that are nonnegative, whose flip values are nonnegative and whose "
                    + "flip value is one exactly at the empty flip, the structure on configurations "
                    + "of N unit quaternions takes the cellwise transfer (x, y, z) -> x y^(-1) z and "
                    + "the mixture of c as its reading. Symmetry holds because each overlap is "
                    + "symmetric. Transfer invariance is the invariance of the mixture under "
                    + "simultaneous two-sided translation. The Gram forms are nonnegative because "
                    + "the weights are. Nonnegativity follows from the expansion in the flip values. "
                    + "The flip value of the empty set is the total weight, so the weights have total "
                    + "one; every cell lies in a set of positive weight, since otherwise the flip of "
                    + "that cell alone would have the value of the empty flip; so a pair reads one "
                    + "exactly when y = x signFlip(A) with flip value one, which forces A to be empty "
                    + "and y = x."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-comparison-criterion"),
                DeclarationHandle.Create(Prefix + "exists_ternaryComparison_mixture_iff"),
                H("When a mixture is the reading of a comparison structure"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, C, Colon, Weights, Comma, Esc,
                    Open, Exists, Sp, Structure, Sp, InMacro, Sp, Call("TernaryComparison", Cells), Comma, Sp,
                    Call("kappa", Structure), Sp, Eq, Sp, Mixture, Close, Sp, Iff, Esc,
                    WeightsNonneg, Sp, Land, Sp, FlipsNonneg, Sp, Land, Sp, FlipOne))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For all real weights c and every N, including N = 0, the mixture of c is the "
                        + "reading of some ternary comparison structure on configurations of N unit "
                        + "quaternions exactly when the weights are nonnegative, every flip value is "
                        + "nonnegative, and the flip value is one exactly at the empty flip. The forward "
                        + "direction uses only the axioms of the reading, so the criterion does not "
                        + "depend on the transfer; the structure defined above, with the cellwise "
                        + "transfer, is the witness of the backward direction.")),
                    Paragraph(Text(
                        "If such a structure exists, the Gram form of its reading at the 2^N flip "
                        + "configurations with coefficients (-1)^|T intersect A| equals 4^N c(T), so every "
                        + "weight is nonnegative. Every flip value is a value of the reading, hence "
                        + "nonnegative. A flip value is one exactly when the flip configuration reads "
                        + "one against the configuration of ones, which happens exactly when it equals "
                        + "the configuration of ones, that is, at the empty flip.")),
                    Paragraph(Text(
                        "For a fair law and N >= 1 the weights are nonnegative, the empty flip has the "
                        + "value of the total weight, which is one, and every flip value is at most the "
                        + "total weight. So for fair laws with N >= 1 the criterion reads: every flip "
                        + "value is nonnegative and every nonempty flip has value below one. This form "
                        + "fails for N = 0: then every nonnegative weight on the empty set is a fair "
                        + "law, there is no nonempty flip, and the weight zero gives the reading zero, "
                        + "which cannot read one on the diagonal. The general condition forces the "
                        + "weight one on the empty set.")),
                    Paragraph(Text(
                        "Each of the three conditions is independent of the other two; the following "
                        + "examples are checked by hand and are not part of the formal statement. For "
                        + "N = 1, the weights 3/2 on the empty set and -1/2 on the cell have flip "
                        + "values 1 and 2, but the Gram form at the configurations 1 and -1 with "
                        + "coefficients 1 and -1 is 1 + 1 - 2 - 2 = -2. For N = 2, the weights 1/2 on "
                        + "each single cell have flip values 1, 0, 0 and -1 at the empty set, the two "
                        + "single cells and the pair. For N = 2, the tensor law with weight 1/2 on the "
                        + "empty set and on the pair has flip values 1, 0, 0, 1, so the flip value is "
                        + "one at the full flip.")),
                    Paragraph(Text(
                        "The two-cell joint reading with weight epsilon is the mixture with weights "
                        + "(1 + epsilon)/4 on the empty set and on the pair and (1 - epsilon)/4 on each "
                        + "single cell. Its flip values are 1, 0, 0 and epsilon, so the criterion reads "
                        + "-1 <= epsilon <= 1, 0 <= epsilon and epsilon different from 1, that is "
                        + "0 <= epsilon < 1. This agrees with the separate two-cell theorem of the "
                        + "repository; the two statements live on different carriers, pairs of unit "
                        + "quaternions and functions on two cells, and the two-cell theorem is not "
                        + "derived formally from this one. These computations are checked by hand and "
                        + "are not part of the formal statement.")),
                    Paragraph(Text(
                        "For N = 3, the law (1 + n_1 n_2 + n_1 n_3 + n_2 n_3)/4, with weight 1/4 on "
                        + "the empty set and on each pair of cells, is a fair law whose flip values are "
                        + "0 at every nonempty flip except the full flip, where the value is one. So "
                        + "the mixture is nonnegative, but it reads one at the full flip and is not the "
                        + "reading of a comparison structure; this is checked by hand and is not part "
                        + "of the formal statement.")),
                    Paragraph(Text(
                        "The third condition has an equivalent form, checked by hand and not part of "
                        + "the formal statement: for nonnegative weights of total one, the flip value "
                        + "of A is one exactly when every set of positive weight meets A in an even "
                        + "number of cells. So the flip value is one only at the empty flip exactly "
                        + "when the sets of positive weight span all sets of cells under symmetric "
                        + "difference."))),
                DescribeRole.Theorem))));
}
