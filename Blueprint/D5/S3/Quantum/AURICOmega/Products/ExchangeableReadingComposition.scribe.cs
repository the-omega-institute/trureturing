using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class ExchangeableReadingCompositionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.";

    private static readonly LibraryNoteRef BoundedSkewness =
        LibraryNoteRef.Create("D5/L/StatisticalMechanics/meerweeks2024boundedmoments");

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Unit { get; } = Seq(Op("unitary"), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula M { get; } = F.Id("M");

    private static Formula P { get; } = F.Id("p");

    private static Formula Q { get; } = F.Id("q");

    private static Formula R { get; } = F.Id("r");

    private static Formula S { get; } = F.Id("s");

    private static Formula T { get; } = F.Id("t");

    private static Formula U { get; } = F.Id("u");

    private static Formula V { get; } = F.Id("v");

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula First { get; } = F.Id("a");

    private static Formula Second { get; } = F.Id("b");

    private static Formula Operation { get; } = F.Id("F");

    private static Formula Family { get; } = F.Id("f");

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Configs(Formula cells) => Seq(Op("Fin"), Sp, cells, Sp, To, Sp, Unit);

    private static Formula Member(Formula cells) => Subscript(Family, cells);

    private static Formula Append(Formula first, Formula second) => Seq(Op("append"), Pair(first, second));

    private static Formula Consistent { get; } = Seq(Op("IsConsistentFamily"), Open, Family, Close);

    private static Formula Replaceable { get; } = Seq(Op("IsPairReplaceable"), Open, Family, Close);

    private static Formula Compositional { get; } = Seq(Op("IsCompositional"), Open, Family, Close);

    private static Formula Flip(Formula order) => Seq(Op("flipValue"), Pair(Family, order));

    private static Formula FlipTwo { get; } = Flip(D(2));

    private static Formula FlipThree { get; } = Flip(D(3));

    private static Formula Bound(Formula value) =>
        Seq(value, Sp, Cdot, Sp, Open, D(1), Sp, Minus, Sp, value, Close);

    private static Formula Extremal { get; } = Seq(FlipThree, Sp, Eq, Sp, Bound(FlipTwo));

    private static Formula ForallCells(Formula cells) =>
        Seq(Forall, Sp, cells, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula ForallConfigs(Formula first, Formula second, Formula cells) =>
        Seq(Forall, Sp, first, Comma, Sp, second, Colon, Configs(cells), Comma, Sp);

    private static Formula IsIterated { get; } =
        Seq(ForallCells(N), Member(N), Sp, Eq, Sp,
            Subscript(Superscript(Kappa, Seq(Open, N, Close)), FlipTwo));

    private static Formula IsTwoPoint { get; } =
        Seq(ForallCells(N), Member(N), Sp, Eq, Sp,
            Subscript(Superscript(Op("exch"), Seq(Open, N, Close)),
                Subscript(Mu, Seq(Op("toNNReal"), Open, FlipTwo, Close))));

    private static Formula Composes { get; } =
        Seq(Forall, Sp, N, Comma, Sp, M, Sp, InMacro, Sp, Naturals, Comma, Sp,
            ForallConfigs(X, Y, N), ForallConfigs(U, V, M), Esc,
            Member(Seq(N, Sp, Plus, Sp, M)), Pair(Append(X, U), Append(Y, V)), Sp, Eq, Sp,
            Operation, Pair(Seq(Member(N), Pair(X, Y)), Seq(Member(M), Pair(U, V))));

    private static Formula OperationType { get; } =
        Seq(Operation, Colon, Reals, Sp, To, Sp, Reals, Sp, To, Sp, Reals, Comma, Sp);

    private static Formula Interval(Formula lower, Formula upper) =>
        Seq(OpenBracket, lower, Comma, Sp, upper, CloseBracket);

    private static Formula UnitInterval { get; } = Interval(D(0), D(1));

    private static Formula NonnegFamily { get; } =
        Seq(ForallCells(N), ForallConfigs(X, Y, N), D(0), Sp, Le, Sp, Member(N), Pair(X, Y));

    private static Formula Values(Formula condition) =>
        Seq(OpenBrace, T, Sp, InMacro, Sp, Reals, Sp, Mid, Sp,
            Exists, Sp, Family, Comma, Sp, condition, Sp, Land, Sp,
            FlipTwo, Sp, Eq, Sp, Varepsilon, Sp, Land, Sp, FlipThree, Sp, Eq, Sp, T, CloseBrace);

    private static Formula ForallParameter { get; } =
        Seq(Forall, Sp, Varepsilon, Sp, InMacro, Sp, Reals, Comma, Esc);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A consistent family of marginal readings with the value epsilon at two flipped cells takes at three "
        + "flipped cells a value between -epsilon (1 - epsilon) and epsilon (1 - epsilon). One binary operation "
        + "gives the reading of two blocks of cells from the readings of the blocks exactly when this value is "
        + "epsilon (1 - epsilon), and then the family is the iterated two-cell rule.",
        H("Consistent families that compose by one binary operation"),
        Blocks(
            Describe.Lean(DescribeId.Create("exchangeable-reading-composition-pair-replaceable"),
                DeclarationHandle.Create(Prefix + "IsPairReplaceable"),
                H("Replacing two cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Replaceable, Sp, Iff, Esc, ForallCells(N),
                    ForallConfigs(P, Q, D(2)), ForallConfigs(R, S, D(2)), ForallConfigs(X, Y, N), Esc,
                    Member(D(2)), Pair(P, Q), Sp, Eq, Sp, Member(D(2)), Pair(R, S), Sp, Implies, Esc,
                    Member(Seq(D(2), Sp, Plus, Sp, N)), Pair(Append(P, X), Append(Q, Y)), Sp, Eq, Sp,
                    Member(Seq(D(2), Sp, Plus, Sp, N)), Pair(Append(R, X), Append(S, Y))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On this page f has one real function f_N of two configurations of N unit-quaternion cells "
                    + "for every N, and append(p, x) lists the cells of p and then the cells of x. The family f "
                    + "is pair replaceable when two pairs of two-cell configurations with the same two-cell "
                    + "reading can replace each other in the presence of any further cells. The definition does "
                    + "not ask that f is consistent."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchangeable-reading-composition-compositional"),
                DeclarationHandle.Create(Prefix + "IsCompositional"),
                H("Composing two blocks of cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Compositional, Sp, Iff, Esc, Exists, Sp, OperationType, Composes))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The family f is compositional when one operation F on real numbers gives the reading of "
                    + "two blocks of cells from the readings of the two blocks. The same F serves for all "
                    + "numbers of cells, zero included, and for all configurations. F is any function of two "
                    + "real numbers. It is not assumed to be continuous, commutative or associative."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchangeable-reading-composition-upper-bound"),
                DeclarationHandle.Create(Prefix + "flipValue_three_le"),
                H("Upper bound at three flipped cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent, Sp, Implies, Sp, FlipThree, Sp, Le, Sp, Bound(FlipTwo)))),
                AssessedProvenance.FromRepo(BoundedSkewness),
                Blocks(
                    Paragraph(Text(
                        "Write m_k = flipValue(f, k) for the value of f_k when all k cells are flipped, and "
                        + "epsilon = m_2. By the module on consistent families of marginal readings, a "
                        + "consistent family f consists of the readings of a probability measure mu on [-1, 1] "
                        + "with mean zero, and m_k is the integral of q^k. By the module on the two-cell "
                        + "member, 0 <= epsilon <= 1.")),
                    Paragraph(Text(
                        "The function (1 - q)(q + epsilon)^2 is nonnegative on [-1, 1]. It equals "
                        + "epsilon^2 + (2 epsilon - epsilon^2) q + (1 - 2 epsilon) q^2 - q^3. With mass one, mean "
                        + "zero and second moment epsilon its integral is epsilon (1 - epsilon) - m_3. So "
                        + "m_3 <= epsilon (1 - epsilon).")),
                    Paragraph(Text(
                        "In terms of mu this is a known bound. Meer and Weeks bound the skewness of a "
                        + "distribution with maximum value x_max, mean m and standard deviation sigma > 0 from "
                        + "above by 1/delta - delta, where delta = sigma/(x_max - m). The bound also holds when "
                        + "x_max is only an upper bound of the values. For mean zero, values at most 1 and "
                        + "variance epsilon it reads m_3 <= epsilon (1 - epsilon). The proof here integrates one "
                        + "nonnegative polynomial and includes epsilon = 0.")),
                    Paragraph(Text(
                        "The hypothesis that f is consistent is necessary. The constant functions f_N = 1 give "
                        + "m_2 = m_3 = 1, and 1 <= 0 is false. This example is checked by hand and not part of "
                        + "the formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-composition-lower-bound"),
                DeclarationHandle.Create(Prefix + "neg_le_flipValue_three"),
                H("Lower bound at three flipped cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent, Sp, Implies, Sp,
                    Minus, Open, Bound(FlipTwo), Close, Sp, Le, Sp, FlipThree))),
                AssessedProvenance.FromRepo(BoundedSkewness),
                Blocks(
                    Paragraph(Text(
                        "The image of mu under q -> -q is again a probability measure on [-1, 1] with mean "
                        + "zero. Its readings form a consistent family whose value at k flipped cells is "
                        + "(-1)^k m_k. This family has the same epsilon and the value -m_3 at three flipped "
                        + "cells, and the upper bound for it is the lower bound for f. Written for mu itself, "
                        + "epsilon (1 - epsilon) + m_3 is the integral of (1 + q)(q - epsilon)^2.")),
                    Paragraph(Text(
                        "This is the skewness bound of Meer and Weeks for a distribution with values at least "
                        + "x_min, mean m and standard deviation sigma > 0: the skewness is at least "
                        + "delta - 1/delta, where delta = sigma/(m - x_min). For mean zero, values at least -1 "
                        + "and variance epsilon it reads m_3 >= -epsilon (1 - epsilon).")),
                    Paragraph(Text(
                        "The constant functions f_N = -1 give m_2 = m_3 = -1, and 2 <= -1 is false, so the "
                        + "hypothesis that f is consistent is necessary here as well. This example is checked "
                        + "by hand and not part of the formal statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-composition-equality"),
                DeclarationHandle.Create(Prefix + "flipValue_three_eq_iff"),
                H("The upper bound is attained only by the iterated two-cell rule"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent, Sp, Implies, Esc,
                    Open, Extremal, Sp, Iff, Sp, IsIterated, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here kappa^(N)_epsilon is the reading iteratedReading of N cells: the two-cell rule "
                        + "twoCellRule(epsilon, a, b) = a b + epsilon (1 - a)(1 - b), folded over the "
                        + "single-cell readings. Among the consistent families with a given epsilon, this family "
                        + "and no other has the value epsilon (1 - epsilon) at three flipped cells.")),
                    Paragraph(Text(
                        "If m_3 = epsilon (1 - epsilon), the integral of the nonnegative function "
                        + "(1 - q)(q + epsilon)^2 is zero, so q = 1 or q = -epsilon almost everywhere. At these "
                        + "two points q^k equals (epsilon + (-epsilon)^k)/(1 + epsilon) + "
                        + "(1 - (-epsilon)^k)/(1 + epsilon) q. The mean is zero, so "
                        + "m_k = (epsilon + (-epsilon)^k)/(1 + epsilon) for every k. These are the values of "
                        + "the iterated rule at flipped cells, and a consistent family is determined by its "
                        + "values at flipped cells. Conversely, the formula with k = 3 gives "
                        + "epsilon (1 - epsilon)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-composition-criteria"),
                DeclarationHandle.Create(Prefix + "tfae_compositional"),
                H("When a consistent family is compositional"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent, Sp, Implies, Esc,
                    Op("TFAE"), Sp, OpenBracket,
                    Replaceable, Comma, Esc,
                    Compositional, Comma, Esc,
                    Open, IsIterated, Close, Comma, Esc,
                    Open, IsTwoPoint, Close, Comma, Esc,
                    Extremal, CloseBracket))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Five conditions on a consistent family are equivalent. It is pair replaceable. It is "
                        + "compositional. It is the two-cell rule with parameter epsilon, iterated over the "
                        + "cells. It consists of the readings of the two-point law mu_epsilon, which has the "
                        + "mass epsilon/(1 + epsilon) at 1 and the mass 1/(1 + epsilon) at -epsilon. Its value "
                        + "at three flipped cells is epsilon (1 - epsilon). The two-point law is defined for a "
                        + "nonnegative real parameter, and toNNReal(epsilon) = epsilon because epsilon >= 0.")),
                    Paragraph(Text(
                        "The last and the third condition are equivalent by the preceding theorem. The third "
                        + "and the fourth are equivalent because the readings of the two-point law are the "
                        + "iterated rule. The iterated rule is compositional with the two-cell rule as "
                        + "operation: the fold over two blocks is the rule applied to the folds over the "
                        + "blocks. A compositional family is pair replaceable, since the reading of 2 + N cells "
                        + "depends on the first two cells only through their reading.")),
                    Paragraph(Text(
                        "For the step from the first condition to the last, choose unit quaternions u and v "
                        + "with the single-cell reading k(u, v) = epsilon. They exist because the single-cell "
                        + "reading takes every value in [0, 1]. Two flipped cells have the reading epsilon. A "
                        + "cell that reads u against v together with a cell that is held equal has the reading "
                        + "epsilon as well. Add one flipped cell to both. The first configuration has the value "
                        + "m_3. In the second the equal cell can be removed, and the two remaining cells have "
                        + "the single-cell readings epsilon and 0. The two-cell member is the two-cell rule of "
                        + "the single-cell readings, so the value is epsilon (1 - epsilon). Only the case N = 1 "
                        + "of pair replacement is used.")),
                    Paragraph(Text(
                        "Example with epsilon = 1/2, checked by hand and not part of the formal statement. The "
                        + "law with mass 1/2 at 0 and 1/4 at each of -1 and 1 has the values 1, 0, 1/2, 0 at "
                        + "0, 1, 2, 3 flipped cells. Since 0 is not 1/4, its family is not compositional: no "
                        + "operation gives all readings of two blocks from the readings of the blocks."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-composition-operation"),
                DeclarationHandle.Create(Prefix + "operation_eq_twoCellRule"),
                H("The operation is the two-cell rule"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent, Sp, Implies, Sp, Forall, Sp, OperationType, Esc,
                    Open, Composes, Close, Sp, Implies, Esc,
                    Forall, Sp, First, Comma, Sp, Second, Sp, InMacro, Sp, UnitInterval, Comma, Sp,
                    Operation, Pair(First, Second), Sp, Eq, Sp,
                    Op("twoCellRule"), Open, FlipTwo, Comma, Sp, First, Comma, Sp, Second, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "If F gives the reading of two blocks of cells of a consistent family from the readings "
                        + "of the blocks, then F(a, b) = a b + epsilon (1 - a)(1 - b) for all a and b in "
                        + "[0, 1]. Choose one cell with the single-cell reading a and one cell with the "
                        + "single-cell reading b. The equation for F with N = M = 1 says that the two-cell "
                        + "member at these cells is F(a, b), and the two-cell member is the two-cell rule of the "
                        + "single-cell readings.")),
                    Paragraph(Text(
                        "The restriction to [0, 1] is necessary. The family is then the iterated rule with "
                        + "0 <= epsilon <= 1, whose readings all lie in [0, 1], so F can have any values "
                        + "outside [0, 1]^2. This remark is checked by hand and not part of the formal "
                        + "statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-composition-range"),
                DeclarationHandle.Create(Prefix + "flipValue_three_range"),
                H("All values at three flipped cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallParameter, Values(Consistent), Sp, Eq, Sp,
                    Interval(Seq(Minus, Open, Bound(Varepsilon), Close), Bound(Varepsilon))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every real epsilon the consistent families with the value epsilon at two flipped "
                        + "cells take at three flipped cells exactly the values between -epsilon (1 - epsilon) "
                        + "and epsilon (1 - epsilon). The two bounds above show that no other value occurs.")),
                    Paragraph(Text(
                        "Let 0 <= epsilon <= 1. The upper end is the value of the iterated two-cell rule "
                        + "with parameter epsilon. The "
                        + "lower end is the value of the family that belongs to the reflected measure of this "
                        + "rule. A convex combination of two consistent families is a consistent family, and "
                        + "its values at flipped cells are the convex combinations of the two values. So the "
                        + "set of values is convex and contains the interval between its ends.")),
                    Paragraph(Text(
                        "For epsilon outside [0, 1] both sides are empty, because m_2 lies in [0, 1] for every "
                        + "consistent family and epsilon (1 - epsilon) < 0 puts the lower end above the upper "
                        + "end."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-composition-nonnegative-range"),
                DeclarationHandle.Create(Prefix + "flipValue_three_range_of_nonneg"),
                H("All values at three flipped cells of nonnegative families"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallParameter,
                    Values(Seq(Consistent, Sp, Land, Sp, Open, NonnegFamily, Close)), Sp, Eq, Sp,
                    Interval(D(0), Bound(Varepsilon))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here all members of the family are nonnegative, for every number of cells. For "
                        + "every real epsilon the values at three flipped cells are then exactly the numbers "
                        + "between 0 and epsilon (1 - epsilon). The lower bound is the nonnegativity of f_3, "
                        + "and the upper bound holds for every consistent family.")),
                    Paragraph(Text(
                        "Let 0 <= epsilon <= 1. The upper end is the value of the iterated rule "
                        + "with parameter epsilon. This family is "
                        + "nonnegative because the two-cell rule maps [0, 1]^2 into [0, 1]. The lower end is the "
                        + "value of 1 - epsilon times the iterated rule with parameter 0 plus epsilon times the "
                        + "iterated rule with parameter 1. Convex combinations keep the families consistent and "
                        + "nonnegative, so all values between the ends occur.")),
                    Paragraph(Text(
                        "For epsilon outside [0, 1] both sides are empty, because m_2 lies in [0, 1] for every "
                        + "consistent family and epsilon (1 - epsilon) < 0."))),
                DescribeRole.Theorem))));
}
