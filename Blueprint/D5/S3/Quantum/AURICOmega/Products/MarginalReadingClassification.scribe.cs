using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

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

    private static Formula C { get; } = F.Id("c");

    private static Formula S { get; } = F.Id("S");

    private static Formula T { get; } = F.Id("T");

    private static Formula A { get; } = F.Id("A");

    private static Formula B { get; } = F.Id("B");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula Weights { get; } =
        Seq(Superscript(D(2), FinN), Sp, To, Sp, Reals);

    private static Formula Value(Formula set) => Seq(C, Open, set, Close);

    private static Formula Flip(Formula set) =>
        Seq(Operatorname, Grp(F.Id("signFlip")), Open, set, Close);

    private static Formula Mixture(Formula weights) =>
        Subscript(Seq(Operatorname, Grp(F.Id("mixture"))), weights);

    private static Formula OverSets(Formula set) => Subscript(Sum, Seq(set, Sp, Subseteq, Sp, FinN));

    private static Formula Sign(Formula left, Formula right) =>
        Superscript(Seq(Open, Minus, D(1), Close),
            Seq(Lvert, Sp, OpenBrace, Cell, Sp, InMacro, Sp, left, Sp, Mid, Sp, Cell, Sp, InMacro, Sp, right,
                CloseBrace, Sp, Rvert));

    private static Formula CellOverlaps(Formula left, Formula right) =>
        Seq(Subscript(Prod, Seq(Cell, Sp, InMacro, Sp, S)), Sp, Inner(left, right));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The marginal readings of N unit-quaternion cells are the mixtures of products of cell overlaps "
        + "whose weights form a fair law, and the fair law is unique.",
        H("Classification of the marginal readings of quaternion cells"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-mixture"),
                DeclarationHandle.Create(Prefix + "mixture"),
                H("Mixture of products of cell overlaps"),
                StatementSource.FromAuthor(Disp(Seq(
                    Mixture(C), Pair(X, Y), Sp, Eq, Sp, OverSets(S), Sp, Value(S), Sp,
                    CellOverlaps(Subscript(X, Cell), Subscript(Y, Cell))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Real weights c on the sets of cells define a function of two configurations: "
                    + "the sum over all sets S of cells of c(S) times the product of the overlaps "
                    + "inner(x_a, y_a) over the cells a of S. The empty set contributes the constant "
                    + "c(empty set)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-fair-law"),
                DeclarationHandle.Create(Prefix + "IsFairLaw"),
                H("Fair law on the sets of cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Value(S), Sp, Geq, Sp, D(0), Comma, Quad, Sp,
                    Subscript(Sum, Seq(OpenBrace, Cell, CloseBrace, Sp, Subseteq, Sp, S, Sp, Subseteq, Sp, FinN)), Sp,
                    Value(S), Sp, Eq, Sp, Fraction(D(1), D(2)), Comma, Quad, Sp,
                    Subscript(Sum, Seq(S, Sp, Subseteq, Sp, FinN, Sp, Setminus, Sp, OpenBrace, Cell, CloseBrace)), Sp,
                    Value(S), Sp, Eq, Sp, Fraction(D(1), D(2))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Weights c on the sets of cells form a fair law when every weight is nonnegative "
                    + "and, for every cell a, the sets that contain a and the sets that do not contain a "
                    + "each have total weight 1/2. For N >= 1 these are exactly the joint laws of N "
                    + "random bits, each of which is fair: c(S) is the probability that the set of "
                    + "cells with bit one is S. For N = 0 the two sum conditions are empty and only "
                    + "nonnegativity remains."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-product-gram"),
                DeclarationHandle.Create(Prefix + "gram_prod_inner_nonneg"),
                H("Gram forms of a product of cell overlaps"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Esc,
                    Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Forall, Sp, F.Id("p"), Colon, Operatorname, Grp(F.Id("Fin")), Sp, F.Id("n"), Sp, To, Sp,
                    Open, Cells, Close, Comma, Esc,
                    Forall, Sp, C, Colon, Operatorname, Grp(F.Id("Fin")), Sp, F.Id("n"), Sp, To, Sp, Reals, Comma, Esc,
                    D(0), Sp, Le, Sp,
                    Subscript(Sum, F.Id("i")), Subscript(Sum, F.Id("j")), Sp,
                    Subscript(C, F.Id("i")), Subscript(C, F.Id("j")), Sp,
                    CellOverlaps(Seq(Subscript(F.Id("p"), F.Id("i")), Open, Cell, Close),
                        Seq(Subscript(F.Id("p"), F.Id("j")), Open, Cell, Close))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every set S of cells, the function of two configurations that multiplies the "
                    + "overlaps of the cells in S has nonnegative finite Gram forms. The proof is by "
                    + "induction on S. Writing the overlap of two quaternions as the sum of the products "
                    + "of their four coordinates turns the Gram form of a kernel times one more overlap "
                    + "into a sum of four Gram forms of the kernel, with coefficients multiplied by one "
                    + "coordinate."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-flip-one"),
                DeclarationHandle.Create(Prefix + "signFlip_eq_one_iff"),
                H("The flip configuration of ones"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, A, Sp, Subseteq, Sp, FinN, Comma, Esc,
                    Flip(A), Sp, Eq, Sp, D(1), Sp, Iff, Sp, A, Sp, Eq, Sp, Emptyset))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every set A of cells, the flip configuration of A is the configuration 1 "
                    + "exactly when A is empty. The flip configuration of the empty set is 1 in every "
                    + "cell. If a cell a lies in A, then the value of signFlip(A) in cell a is -1, "
                    + "whose real part is -1 and not 1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-flip-value"),
                DeclarationHandle.Create(Prefix + "mixture_one_flip"),
                H("Value of a mixture at a flip configuration"),
                StatementSource.FromAuthor(Disp(Seq(
                    Mixture(C), Pair(D(1), Flip(A)), Sp, Eq, Sp, OverSets(S), Sp, Value(S), Sp, Sign(S, A)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For all weights c and every set A of cells, the mixture evaluated at the "
                    + "configuration 1 and the flip configuration of A is the sum of the weights c(S) "
                    + "with the signs (-1)^|S intersect A|. The overlap of 1 with the value of signFlip(A) "
                    + "in cell a is -1 if a lies in A and 1 otherwise, so the product over S is -1 "
                    + "raised to the number of cells of S that lie in A. No hypothesis on c is "
                    + "needed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-weight-recovery"),
                DeclarationHandle.Create(Prefix + "sum_flip_mixture"),
                H("Recovery of one weight from the flip values"),
                StatementSource.FromAuthor(Disp(Seq(
                    OverSets(A), Sp, OverSets(B), Sp, Sign(T, A), Sp, Sign(T, B), Sp,
                    Mixture(C), Pair(Flip(A), Flip(B)), Sp, Eq, Sp, Superscript(D(4), N), Sp, Value(T)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For all weights c and every set T of cells, the double sum over all pairs of flip "
                    + "configurations of the mixture, with the signs (-1)^|T intersect A| and "
                    + "(-1)^|T intersect B|, equals 4^N c(T). The value of the mixture at "
                    + "(signFlip(A), signFlip(B)) is the sum of c(S) times the signs of S against A and "
                    + "against B. The sign functions of the sets of cells are orthogonal: the sum over "
                    + "A of the product of the signs of S and of T against A is 2^N when S = T and 0 "
                    + "otherwise. Summing over A and over B therefore isolates c(T) with the factor "
                    + "2^N 2^N = 4^N."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-single-recovery"),
                DeclarationHandle.Create(Prefix + "sum_mixture_one_flip"),
                H("Recovery of one weight from the base-point flip values"),
                StatementSource.FromAuthor(Disp(Seq(
                    OverSets(A), Sp, Sign(T, A), Sp,
                    Mixture(C), Pair(D(1), Flip(A)), Sp, Eq, Sp, Superscript(D(2), N), Sp, Value(T)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For all weights c and every set T of cells, the sum over the flip configurations of "
                    + "the mixture at 1 and signFlip(A), with the sign (-1)^|T intersect A|, equals "
                    + "2^N c(T). The value at (1, signFlip(A)) is the sum of c(S) with the sign of S "
                    + "against A, and the orthogonality of the sign functions isolates c(T) with the "
                    + "factor 2^N. The weights are therefore given explicitly by the 2^N values at the "
                    + "base point: c(T) = 2^(-N) sum_A (-1)^|T intersect A| mixture_c(1, signFlip(A))."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-mixture-translate"),
                DeclarationHandle.Create(Prefix + "mixture_translate"),
                H("Translation invariance of a mixture"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, C, Colon, Weights, Comma, Esc,
                    Forall, Sp, F.Id("g"), Comma, Sp, F.Id("h"), Comma, Sp, X, Comma, Sp, Y, Colon, Cells, Comma, Esc,
                    Mixture(C), Pair(Seq(F.Id("g"), Sp, X, Sp, F.Id("h")), Seq(F.Id("g"), Sp, Y, Sp, F.Id("h"))),
                    Sp, Eq, Sp,
                    Mixture(C), Pair(X, Y)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For all real weights c on the sets of cells and all configurations g, h, x and y, "
                    + "the mixture at the translated configurations g x h and g y h, multiplied cell by "
                    + "cell, equals the mixture at x and y. The overlap of two unit quaternions is "
                    + "invariant under simultaneous left multiplication by g_a and right multiplication "
                    + "by h_a, so every product of cell overlaps is invariant. No hypothesis on c is "
                    + "needed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-mixture-gram"),
                DeclarationHandle.Create(Prefix + "gram_nonneg_mixture_iff"),
                H("Gram forms of a mixture"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, C, Colon, Weights, Comma, Esc,
                    Open,
                    Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Forall, Sp, F.Id("p"), Colon, Operatorname, Grp(F.Id("Fin")), Sp, F.Id("n"), Sp, To, Sp,
                    Open, Cells, Close, Comma, Esc,
                    Forall, Sp, Seq(C, Apos), Colon, Operatorname, Grp(F.Id("Fin")), Sp, F.Id("n"), Sp, To, Sp,
                    Reals, Comma, Esc,
                    D(0), Sp, Le, Sp,
                    Subscript(Sum, F.Id("i")), Subscript(Sum, F.Id("j")), Sp,
                    Subscript(Seq(C, Apos), F.Id("i")), Subscript(Seq(C, Apos), F.Id("j")), Sp,
                    Mixture(C), Pair(Subscript(F.Id("p"), F.Id("i")), Subscript(F.Id("p"), F.Id("j"))),
                    Close, Sp, Iff, Sp,
                    Forall, Sp, S, Sp, Subseteq, Sp, FinN, Comma, Esc, D(0), Sp, Le, Sp, Value(S)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For all real weights c on the sets of cells, every finite Gram form of the mixture "
                    + "is nonnegative exactly when every weight is nonnegative. If every weight is "
                    + "nonnegative, a Gram form of the mixture is the sum over S of c(S) times the Gram "
                    + "form of the product of the cell overlaps over S, which is nonnegative. "
                    + "Conversely, the Gram form at the 2^N flip configurations with the signs "
                    + "(-1)^|T intersect A| as coefficients equals 4^N c(T)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-fair-mixture"),
                DeclarationHandle.Create(Prefix + "isMarginalReading_mixture"),
                H("The mixture of a fair law is a marginal reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    Operatorname, Grp(F.Id("IsFairLaw")), Open, C, Close, Sp, Implies, Sp,
                    Operatorname, Grp(F.Id("IsMarginalReading")), Open, Mixture(C), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For weights c that form a fair law, the mixture is a marginal reading. The overlap "
                    + "of unit quaternions is invariant under two-sided translation, so each product of "
                    + "overlaps is. The Gram forms of the mixture are nonnegative combinations of the "
                    + "Gram forms of products of overlaps. At the configuration 1 and the configuration "
                    + "1[a -> v] every overlap outside cell a equals one, so the mixture equals the "
                    + "weight of the sets without a plus the weight of the sets with a times "
                    + "inner(1, v), which is (1 + inner(1, v))/2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-mixture-injective"),
                DeclarationHandle.Create(Prefix + "mixture_injective"),
                H("The weights are determined by the mixture"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, C, Comma, Sp, C, Apos, Colon, Weights, Comma, Esc,
                    Mixture(C), Sp, Eq, Sp, Mixture(Seq(C, Apos)), Sp, Implies, Sp, C, Sp, Eq, Sp, C, Apos))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Two families of weights on the sets of cells that define the same function of two "
                    + "configurations are equal. The signed double sum of the flip values recovers "
                    + "each weight multiplied by 4^N, which is not zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-classification"),
                DeclarationHandle.Create(Prefix + "isMarginalReading_iff"),
                H("Classification of the marginal readings"),
                StatementSource.FromAuthor(Disp(Seq(
                    Operatorname, Grp(F.Id("IsMarginalReading")), Open, Kappa, Close, Sp, Iff, Sp,
                    Exists, Bang, Sp, C, Colon, Weights, Comma, Esc,
                    Operatorname, Grp(F.Id("IsFairLaw")), Open, C, Close, Sp, Land, Sp,
                    Kappa, Sp, Eq, Sp, Mixture(C)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A real function kappa of two configurations of N unit-quaternion cells is a "
                        + "marginal reading exactly when it is the mixture of a fair law, and that fair "
                        + "law is unique. For N >= 1 the marginal readings therefore correspond one to "
                        + "one to the joint laws of N fair bits. For N >= 1 the tensor reading belongs to "
                        + "the law that puts weight 1/2 on the empty set and on the set of all cells.")),
                    Paragraph(Text(
                        "A fair law gives a marginal reading, by the theorem on the mixture of a fair law.")),
                    Paragraph(Text(
                        "Conversely, expand a marginal reading in its flip values and rewrite each "
                        + "weight 1 - k(x_a, y_a) as (1 - inner(x_a, y_a))/2 and each weight k(x_a, y_a) "
                        + "as (1 + inner(x_a, y_a))/2; expanding the products and summing over A gives the "
                        + "mixture with c(S) = 2^(-N) sum_A kappa(1, signFlip(A)) (-1)^|S intersect A|. "
                        + "Nonnegativity of c(T) follows from the Gram form of the reading at the 2^N "
                        + "flip configurations with the signs of T as coefficients, which equals "
                        + "4^N c(T). The base-point condition at a cell a gives the two sums 1/2: with "
                        + "v = 1 the reading is one, and with v = -1 it is zero. Uniqueness is the "
                        + "injectivity of the mixture.")),
                    Paragraph(Text(
                        "Gram nonnegativity cannot be dropped from the definition of a marginal "
                        + "reading. For N = 2 the two-cell reading with parameter 2 is invariant under "
                        + "two-sided translation and satisfies the base-point condition, but its "
                        + "expansion puts the negative weight -1/4 on two of the four sets of cells, so "
                        + "it is not the mixture of a fair law."))),
                DescribeRole.Theorem))));
}
