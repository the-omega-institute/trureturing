using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class ExchangeableReadingFamilyMembersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Inner(Formula left, Formula right) => Seq(Langle, Sp, left, Comma, Sp, right, Sp, Rangle);

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Unit { get; } = Seq(Op("unitary"), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula R { get; } = F.Id("r");

    private static Formula SmallerDim { get; } = F.Id("s");

    private static Formula Family { get; } = F.Id("f");

    private static Formula Other { get; } = F.Id("g");

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula M { get; } = F.Id("M");

    private static Formula ConfigsOf(Formula cells) => Seq(Op("Fin"), Sp, cells, Sp, To, Sp, Unit);

    private static Formula Configs { get; } = ConfigsOf(N);

    private static Formula Member(Formula family, Formula cells) => Subscript(family, cells);

    private static Formula Consistent(Formula family) => Seq(Op("IsConsistentFamily"), Open, family, Close);

    private static Formula Marginal { get; } = Seq(Op("IsMarginalReading"), Open, Kappa, Close);

    private static Formula FlipTwo { get; } = Seq(Op("flipValue"), Pair(Family, D(2)));

    private static Formula FlipTwoIs(Formula value) => Seq(FlipTwo, Sp, Eq, Sp, value);

    private static Formula ForallCells { get; } = Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula ForallConfigs { get; } =
        Seq(Forall, Sp, X, Comma, Sp, Y, Colon, Configs, Comma, Sp);

    private static Formula Nonneg(Formula reading) =>
        Seq(ForallConfigs, D(0), Sp, Le, Sp, reading, Pair(X, Y));

    private static Formula NonnegFamily(Formula family) =>
        Seq(Forall, Sp, M, Sp, InMacro, Sp, Naturals, Comma, Sp,
            Forall, Sp, X, Comma, Sp, Y, Colon, ConfigsOf(M), Comma, Sp,
            D(0), Sp, Le, Sp, Member(family, M), Pair(X, Y));

    private static Formula Determines { get; } =
        Seq(Member(Other, D(2)), Sp, Eq, Sp, Member(Family, D(2)), Sp, Implies, Sp,
            Member(Other, N), Sp, Eq, Sp, Member(Family, N));

    private static Formula MapInto(Formula map, Formula dim) =>
        Seq(map, Colon, Open, Configs, Close, Sp, To, Sp, Superscript(Reals, dim));

    private static Formula Represents(Formula map, Formula reading) =>
        Seq(ForallConfigs, reading, Pair(X, Y), Sp, Eq, Sp,
            Inner(Seq(map, Open, X, Close), Seq(map, Open, Y, Close)));

    private static Formula Dimensions(Formula reading) =>
        Seq(OpenBrace, R, Sp, InMacro, Sp, Naturals, Sp, Mid, Sp,
            Exists, Sp, MapInto(Varphi, R), Comma, Esc, Represents(Varphi, reading), CloseBrace);

    private static Formula CodeRank { get; } =
        Seq(D(1, 7), Sp, Plus, Sp, D(2), Sp, Cdot, Sp, Superscript(D(4), Seq(N, Sp, Minus, Sp, D(1))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a consistent family of marginal readings the value epsilon at two flipped cells lies in [0, 1]. It "
        + "decides when a member is the product or the tensor reading, when the two-cell member determines the "
        + "member of N cells, and the least feature dimension of every member with N >= 1.",
        H("What the two-cell member of a consistent family decides"),
        Blocks(
            Describe.Lean(DescribeId.Create("exchangeable-reading-family-members-bounds"),
                DeclarationHandle.Create(Prefix + "flipValue_two_bounds"),
                H("The value at two flipped cells lies between zero and one"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(Family), Sp, Implies, Sp,
                    D(0), Sp, Le, Sp, FlipTwo, Sp, Land, Sp, FlipTwo, Sp, Le, Sp, D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On this page f is a consistent family, f_N is its member of N cells, and "
                    + "epsilon = flipValue(f, 2) is the value of f_2 when both cells are flipped. By the module on "
                    + "consistent families of marginal readings, f consists of the readings of a "
                    + "probability measure mu on [-1, 1] with mean zero and of no other measure on the real line, "
                    + "and flipValue(f, k) is the k-th moment of mu. So "
                    + "epsilon is the integral of q^2, which lies between 0 and 1 because 0 <= q^2 <= 1 on "
                    + "[-1, 1]."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-family-members-product"),
                DeclarationHandle.Create(Prefix + "member_eq_productReading_iff"),
                H("When a member is the product reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(Family), Sp, Implies, Esc, ForallCells,
                    Open, Member(Family, N), Sp, Eq, Sp, Subscript(Op("productReading"), N), Sp, Iff, Sp,
                    N, Sp, Le, Sp, D(1), Sp, Lor, Sp, FlipTwoIs(D(0)), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The product reading is the product of the single-cell readings k(x_a, y_a). The member of N "
                    + "cells is the product reading exactly when N <= 1 or epsilon = 0. If the integral of q^2 is "
                    + "zero, then mu is the point mass at 0, and its readings are the product readings. For "
                    + "N <= 1 the equality holds for every consistent family and says nothing about epsilon: "
                    + "f_0 is the constant one and f_1 is the single-cell reading."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-family-members-tensor"),
                DeclarationHandle.Create(Prefix + "member_eq_tensorReading_iff"),
                H("When a member is the tensor reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(Family), Sp, Implies, Esc, ForallCells,
                    Open, Member(Family, N), Sp, Eq, Sp, Subscript(Op("tensorReading"), N), Sp, Iff, Sp,
                    N, Sp, Le, Sp, D(1), Sp, Lor, Sp, FlipTwoIs(D(1)), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The tensor reading is (1 + product of the overlaps inner(x_a, y_a))/2. The member of N "
                    + "cells is the tensor reading exactly when N <= 1 or epsilon = 1. The integral of 1 - q^2 is "
                    + "zero exactly when mu gives no mass to the open interval (-1, 1). Then mean zero forces mass "
                    + "1/2 at -1 and at 1, and this law gives the tensor reading. For N <= 1 the product reading, "
                    + "the tensor reading and the member are the same function for every family."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-family-members-determined"),
                DeclarationHandle.Create(Prefix + "tfae_determined_by_two"),
                H("When the two-cell member determines the member of N cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(Family), Sp, Implies, Esc, ForallCells,
                    Op("TFAE"), Sp, OpenBracket,
                    Open, Forall, Sp, Other, Comma, Sp, Consistent(Other), Sp, Implies, Sp, Determines, Close, Comma, Esc,
                    Open, Forall, Sp, Other, Comma, Sp, Consistent(Other), Sp, Implies, Sp,
                    Open, NonnegFamily(Other), Close, Sp, Implies, Sp, Determines, Close, Comma, Esc,
                    Open, N, Sp, Le, Sp, D(2), Sp, Lor, Sp, FlipTwoIs(D(0)), Sp, Lor, Sp, FlipTwoIs(D(1)), Close,
                    CloseBracket))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Three conditions are equivalent. First, every consistent family g with the two-cell "
                        + "member of f has the same member of N cells as f. Second, the same holds for every such "
                        + "g whose members are nonnegative for every number of cells; f itself need not be "
                        + "nonnegative. Third, N <= 2, epsilon = 0 or epsilon = 1.")),
                    Paragraph(Text(
                        "The first condition implies the second because fewer families are compared. For the step "
                        + "from the third to the first, the members of N cells of two families agree exactly when "
                        + "their values at up to N flipped cells agree. The values at 0 and 1 flipped cells are "
                        + "always 1 and 0, so for N <= 2 only epsilon matters. For epsilon = 0 and epsilon = 1 all "
                        + "members are product or tensor readings by the two preceding theorems.")),
                    Paragraph(Text(
                        "For the step from the second to the third, let 0 < epsilon < 1 and N >= 3. Two "
                        + "nonnegative families have the two-cell member of f and differ at "
                        + "three flipped cells, so at least one of them has a member of N cells different from "
                        + "f_N. The first is the two-cell rule F_epsilon(a, b) = a b + epsilon (1 - a)(1 - b), "
                        + "iterated over the cells. Its value at k flipped cells is "
                        + "(epsilon + (-epsilon)^k)/(1 + epsilon), which is epsilon for k = 2 and "
                        + "epsilon (1 - epsilon) > 0 for k = 3. The second is 1 - epsilon times the product "
                        + "reading plus epsilon times the tensor reading. Its values are epsilon for k = 2 and 0 "
                        + "for k = 3. A member of a consistent family is nonnegative when its values at flip "
                        + "configurations are, and (epsilon + (-epsilon)^k)/(1 + epsilon) >= 0. The product and the "
                        + "tensor reading are the cases epsilon = 0 and epsilon = 1 of the iterated rule, so their "
                        + "mixture is nonnegative as well.")),
                    Paragraph(Text(
                        "Example with epsilon = 1/2, checked by hand and not part of the formal statement. The "
                        + "iterated rule is the family of the law with mass 1/3 at 1 and 2/3 at -1/2, and it has "
                        + "the values 1, 0, 1/2, 1/4 at 0, 1, 2, 3 flipped cells. The mixture is the family of "
                        + "the law with mass 1/2 at 0 and 1/4 at each of -1 and 1, and its values are "
                        + "1, 0, 1/2, 0. The two families have the same members of at most two cells and "
                        + "different members of three cells."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-family-members-feature-rank"),
                DeclarationHandle.Create(Prefix + "member_least_feature_rank"),
                H("Least feature dimension of a member"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(Family), Sp, Implies, Esc, ForallCells,
                    D(1), Sp, Le, Sp, N, Sp, Implies, Esc,
                    Op("IsLeast"), Sp, Dimensions(Member(Family, N)), Esc,
                    Op("ite"), Open, FlipTwoIs(D(1)), Comma, Sp,
                    D(1), Sp, Plus, Sp, Superscript(D(4), N), Comma, Sp, Superscript(D(5), N), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A feature map of a reading into dimension r is a map phi into the Euclidean space R^r with "
                        + "inner(phi(x), phi(y)) equal to the reading at (x, y). For N >= 1 the least dimension "
                        + "for the member of N cells is 1 + 4^N if epsilon = 1 and 5^N otherwise. This is the "
                        + "rank theorem of the module on feature rank and named members of the mixtures, with "
                        + "the condition on the mass in (-1, 1) replaced by epsilon = 1.")),
                    Paragraph(Text(
                        "The hypothesis N >= 1 is necessary. The member of zero cells is the constant one, with "
                        + "least dimension 1, while the formula gives 2 for epsilon = 1. For N = 1 both cases give "
                        + "5. For N = 2 the dimensions are 17 for epsilon = 1 and 25 otherwise, and for N = 3 "
                        + "they are 65 and 125. The case N = 0 and these numbers are checked by hand and not "
                        + "part of the formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-family-members-smaller-rank"),
                DeclarationHandle.Create(Prefix + "exists_marginalReading_rank_lt"),
                H("From three cells on, another reading needs fewer dimensions"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallCells, D(3), Sp, Le, Sp, N, Sp, Implies, Esc,
                    Exists, Sp, Kappa, Comma, Sp, Marginal, Sp, Land, Sp, Open, Nonneg(Kappa), Close, Sp, Land, Esc,
                    Op("IsLeast"), Sp, Dimensions(Kappa), Esc, Open, CodeRank, Close, Sp, Land, Esc,
                    Forall, Sp, Family, Comma, Sp, Consistent(Family), Sp, Implies, Sp,
                    Forall, Sp, R, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Forall, Sp, MapInto(Varphi, R), Comma, Esc,
                    Open, Represents(Varphi, Member(Family, N)), Close, Sp, Implies, Sp,
                    CodeRank, Sp, Lt, Sp, R))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every N >= 3 there is a nonnegative marginal reading of N cells whose least feature "
                        + "dimension is exactly 17 + 2 * 4^(N-1), and every feature map of the member of N cells of any "
                        + "consistent family has a larger dimension. One reading serves for all families. The "
                        + "statement does not say that this dimension is the least one among all nonnegative marginal "
                        + "readings of N cells.")),
                    Paragraph(Text(
                        "The reading comes from the linear code with the four sets: empty set, all cells but the first, "
                        + "all cells but the last, and the first and the last cell. Every cell lies in one of "
                        + "them, so the mixture with weight 1/4 on each set is a marginal reading. Its values at flip "
                        + "configurations are 0 or 1, so it is nonnegative. Its least feature dimension is the sum "
                        + "of 4^|S| over the four sets, 1 + 16 + 2 * 4^(N-1), which is smaller than 1 + 4^N and "
                        + "than 5^N for N >= 3.")),
                    Paragraph(Text(
                        "For N = 3 the sets are the empty set, {2, 3}, {1, 2} and {1, 3}. With the overlaps "
                        + "o_1, o_2, o_3 of the cells, the reading is (1 + o_2 o_3 + o_1 o_2 + o_1 o_3)/4, of least "
                        + "dimension 1 + 16 + 16 + 16 = 17 + 2 * 16 = 49. The tensor reading of three "
                        + "cells needs 65 dimensions, and the member of three cells of every family with epsilon "
                        + "different from 1 needs 125. These numbers are checked by hand and not part of the "
                        + "formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-family-members-least-rank"),
                DeclarationHandle.Create(Prefix + "member_least_rank_iff"),
                H("When a member has the least dimension among nonnegative marginal readings"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(Family), Sp, Implies, Esc, ForallCells,
                    Open, N, Sp, Le, Sp, D(2), Sp, Implies, Sp, Nonneg(Member(Family, N)), Close, Sp, Land, Esc,
                    OpenBracket, Open, Forall, Sp, Kappa, Comma, Sp, Marginal, Sp, Implies, Sp,
                    Open, Nonneg(Kappa), Close, Sp, Implies, Esc,
                    Forall, Sp, R, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Forall, Sp, MapInto(Varphi, R), Comma, Sp,
                    Open, Represents(Varphi, Kappa), Close, Sp, Implies, Esc,
                    Exists, Sp, SmallerDim, Sp, Le, Sp, R, Comma, Sp,
                    Exists, Sp, MapInto(Psi, SmallerDim), Comma, Sp,
                    Represents(Psi, Member(Family, N)), Close, Sp, Iff, Esc,
                    N, Sp, Eq, Sp, D(1), Sp, Lor, Sp,
                    Open, N, Sp, Eq, Sp, D(2), Sp, Land, Sp, FlipTwoIs(D(1)), Close, CloseBracket))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The first part says that the members of at most two cells are nonnegative. Their values "
                        + "at 0, 1 and 2 flipped cells are 1, 0 and epsilon, and none of them is negative. "
                        + "A member of three cells can be negative: the law with mass 1/3 at -1 and 2/3 at 1/2 "
                        + "gives the value -1/4 at three flipped cells, which is checked by hand and not part of "
                        + "the formal statement.")),
                    Paragraph(Text(
                        "The second part compares the member of N cells with all nonnegative marginal readings "
                        + "of N cells. In every dimension r in which one of them has a feature map, the member "
                        + "has a feature map into some dimension s <= r, exactly when N = 1, or N = 2 and "
                        + "epsilon = 1.")),
                    Paragraph(Text(
                        "The condition is N = 1 and not N <= 1. With zero cells a marginal reading need not have the "
                        + "value one, because the condition on single cells is empty. The zero reading is then a "
                        + "nonnegative marginal reading with a feature map into dimension 0, while the member is the "
                        + "constant one and has none.")),
                    Paragraph(Text(
                        "For N = 1 the lower bound 1 + 2^(N-1) rankFactor(N) of the module on the rank bound is 5, "
                        + "which is the dimension of the member. For N = 2 the bound is 17. It is attained by "
                        + "the tensor reading, which is the member for epsilon = 1; for every other epsilon the member "
                        + "needs 25 dimensions. For N >= 3 the preceding theorem gives a nonnegative marginal "
                        + "reading with a feature map of smaller dimension than any feature map of the member."))),
                DescribeRole.Theorem))));
}
