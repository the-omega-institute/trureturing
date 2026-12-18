using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class TwoCellReadingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/TwoCellReading.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Cell(string name, byte index) => Subscript(F.Id(name), D(index));

    private static Formula NegCell(string name, byte index) => Seq(Minus, Cell(name, index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Inner(Formula left, Formula right) => Seq(Langle, Sp, left, Comma, Sp, right, Sp, Rangle);

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Unit { get; } = Seq(Operatorname, Grp(F.Id("unitary")), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula Space { get; } = Seq(Unit, Sp, Times, Sp, Unit);

    private static Formula Reading(Formula parameter, Formula left, Formula right) =>
        Seq(Subscript(Kappa, parameter), Pair(left, right));

    private static Formula Single(Formula left, Formula right) => Seq(Kappa, Pair(left, right));

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joint reading of two unit-quaternion cells with a weight on the joint orthogonal channel: "
        + "expansion in the two overlaps, least value, zero set and the configurations of reading one.",
        H("Joint reading of two quaternion cells"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-cell-reading"),
                DeclarationHandle.Create(Prefix + "reading"),
                H("Joint reading with weight epsilon"),
                StatementSource.FromAuthor(Disp(Seq(
                    Reading(Varepsilon, X, Y), Sp, Eq, Sp,
                    Single(Cell("x", 1), Cell("y", 1)), Single(Cell("x", 2), Cell("y", 2)), Sp, Plus, Sp,
                    Varepsilon, Open, D(1), Sp, Minus, Sp, Single(Cell("x", 1), Cell("y", 1)), Close,
                    Open, D(1), Sp, Minus, Sp, Single(Cell("x", 2), Cell("y", 2)), Close, Comma, Quad,
                    Single(F.Id("q"), F.Id("p")), Sp, Eq, Sp,
                    Fraction(Seq(D(1), Sp, Plus, Sp, Inner(F.Id("q"), F.Id("p"))), D(2))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A configuration is a pair x = (x1, x2) of unit quaternions. The single-cell reading "
                    + "kappa(q, p) = (1 + inner(q, p))/2 is the quaternion comparison already present in "
                    + "the repository. The joint reading multiplies the two single-cell readings and adds "
                    + "epsilon times the product of the two complementary readings, so epsilon weighs the "
                    + "channel in which both cells come out orthogonal. The parameter epsilon is an "
                    + "arbitrary real number."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-cell-reading-overlap-expansion"),
                DeclarationHandle.Create(Prefix + "reading_eq_inner"),
                H("Expansion in the two overlaps"),
                StatementSource.FromAuthor(Disp(Seq(
                    Reading(Varepsilon, X, Y), Sp, Eq, Sp,
                    Fraction(Seq(D(1), Sp, Plus, Sp, Varepsilon), D(4)), Sp, Plus, Sp,
                    Fraction(Seq(D(1), Sp, Minus, Sp, Varepsilon), D(4)),
                    Open, Inner(Cell("x", 1), Cell("y", 1)), Sp, Plus, Sp, Inner(Cell("x", 2), Cell("y", 2)), Close,
                    Sp, Plus, Sp, Fraction(Seq(D(1), Sp, Plus, Sp, Varepsilon), D(4)),
                    Inner(Cell("x", 1), Cell("y", 1)), Inner(Cell("x", 2), Cell("y", 2))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Writing a = inner(x1, y1) and b = inner(x2, y2), the joint reading is the polynomial "
                    + "(1 + epsilon)/4 + (1 - epsilon)/4 (a + b) + (1 + epsilon)/4 ab for every real "
                    + "epsilon and every pair of configurations. The constant and the product ab carry "
                    + "the weight (1 + epsilon)/4, the two single overlaps carry (1 - epsilon)/4. The "
                    + "identity follows by expanding the definition and needs no hypothesis."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-cell-reading-least-value"),
                DeclarationHandle.Create(Prefix + "reading_isLeast"),
                H("Least value of the joint reading"),
                StatementSource.FromAuthor(Disp(Seq(
                    Operatorname, Grp(F.Id("IsLeast")), Sp,
                    OpenBrace, Reading(Varepsilon, X, Y), Sp, Mid, Sp, X, Comma, Sp, Y, Sp, InMacro, Sp, Space,
                    CloseBrace, Sp, Min, Pair(D(0), Varepsilon)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every real epsilon the set of all values of the joint reading has least "
                        + "element min(0, epsilon), and that value is attained. The value 0 is attained "
                        + "at y = (-x1, x2), where a = -1 and b = 1. The value epsilon is attained at the "
                        + "joint flip y = (-x1, -x2), where a = b = -1.")),
                    Paragraph(Text(
                        "For the lower bound put s = 1 + a and t = 1 + b, both in the interval [0, 2]. "
                        + "The reading equals (st + epsilon (2 - s)(2 - t))/4, which is affine in each "
                        + "of s and t separately, so its least value over the square is taken at a "
                        + "corner. The four corners give 0, 0, epsilon and 1. No hypothesis on epsilon "
                        + "is needed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-cell-reading-zero-set"),
                DeclarationHandle.Create(Prefix + "reading_zero_set_of_pos"),
                H("Zero set for a positive weight"),
                StatementSource.FromAuthor(Disp(Seq(
                    D(0), Sp, Lt, Sp, Varepsilon, Sp, Implies, Sp, Forall, Sp, X, Sp, InMacro, Sp, Space, Comma, Esc,
                    OpenBrace, Y, Sp, InMacro, Sp, Space, Sp, Mid, Sp, Reading(Varepsilon, X, Y), Sp, Eq, Sp, D(0),
                    CloseBrace, Sp, Eq, Sp,
                    OpenBrace, Pair(Cell("x", 1), NegCell("x", 2)), Comma, Sp, Pair(NegCell("x", 1), Cell("x", 2)),
                    CloseBrace, Sp, Land, Sp,
                    Pair(Cell("x", 1), NegCell("x", 2)), Sp, Neq, Sp, Pair(NegCell("x", 1), Cell("x", 2))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a positive weight epsilon and every configuration x, the reading against x "
                        + "vanishes at exactly the two single flips (x1, -x2) and (-x1, x2), and these "
                        + "two configurations are different. In the corner coordinates s and t the "
                        + "reading is a sum of two nonnegative terms st/4 and epsilon (2 - s)(2 - t)/4; "
                        + "both vanish only when one of s, t is 0 and the other is 2.")),
                    Paragraph(Text(
                        "The hypothesis 0 < epsilon cannot be dropped. At epsilon = 0 the reading is "
                        + "kappa(x1, y1) kappa(x2, y2), which vanishes at every y with y1 = -x1, an "
                        + "infinite set. For epsilon < 0 there are further zeros. Take y with both "
                        + "overlaps equal to c. The reading is "
                        + "(1 + epsilon)/4 + (1 - epsilon) c/2 + (1 + epsilon) c^2/4, which equals "
                        + "epsilon < 0 at c = -1 and 1 at c = 1, so it vanishes for some c strictly "
                        + "between -1 and 1. Such a y is not a single flip, because the overlaps of a "
                        + "single flip are -1 and 1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-cell-reading-one-below-one"),
                DeclarationHandle.Create(Prefix + "reading_eq_one_iff_of_lt_one"),
                H("Reading one identifies the configuration when the weight is below one"),
                StatementSource.FromAuthor(Disp(Seq(
                    Varepsilon, Sp, Lt, Sp, D(1), Sp, Implies, Sp,
                    Forall, Sp, X, Comma, Sp, Y, Sp, InMacro, Sp, Space, Comma, Esc,
                    Open, Reading(Varepsilon, X, Y), Sp, Eq, Sp, D(1), Sp, Iff, Sp, Y, Sp, Eq, Sp, X, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For epsilon < 1 the joint reading equals one exactly on the diagonal y = x. "
                        + "In the corner coordinates the reading minus one is negative on the square "
                        + "except at the corner s = t = 2, which is a = b = 1, that is y1 = x1 and "
                        + "y2 = x2.")),
                    Paragraph(Text(
                        "The hypothesis epsilon < 1 cannot be dropped: at epsilon = 1 the joint flip "
                        + "(-x1, -x2) also has reading one, as the next statement records."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-cell-reading-one-at-one"),
                DeclarationHandle.Create(Prefix + "reading_one_eq_one_iff"),
                H("Reading one at weight one"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, X, Comma, Sp, Y, Sp, InMacro, Sp, Space, Comma, Esc,
                    Reading(D(1), X, Y), Sp, Eq, Sp, D(1), Sp, Iff, Sp,
                    Y, Sp, Eq, Sp, X, Sp, Lor, Sp, Y, Sp, Eq, Sp, Pair(NegCell("x", 1), NegCell("x", 2))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At epsilon = 1 the reading is (1 + ab)/2, which equals one exactly when ab = 1. "
                    + "Since a and b lie in [-1, 1], this happens exactly when a = b = 1 or a = b = -1, "
                    + "that is y = x or y is the joint flip (-x1, -x2). The joint reading at weight one "
                    + "therefore cannot distinguish a configuration from its joint flip."))),
                DescribeRole.Theorem))));
}
