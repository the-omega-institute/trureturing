using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class TwoCellReadingClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/TwoCellReadingClassification.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Unit { get; } = Seq(Operatorname, Grp(F.Id("unitary")), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula Space { get; } = Seq(Unit, Sp, Times, Sp, Unit);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula V { get; } = F.Id("v");

    private static Formula Single(Formula left, Formula right) => Seq(F.Id("k"), Pair(left, right));

    private static Formula Joint(Formula left, Formula right) => Seq(Kappa, Pair(left, right));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The joint readings of two unit-quaternion cells with parameter -1 <= epsilon <= 1 are exactly "
        + "the functions of two pairs that are invariant, positive semidefinite and consistent with the "
        + "single-cell reading at the base point.",
        H("Classification of the joint readings of two quaternion cells"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-cell-reading-classification"),
                DeclarationHandle.Create(Prefix + "existsUnique_reading_iff"),
                H("Classification of the two-cell joint readings"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Exists, Bang, Sp, Varepsilon, Sp, InMacro, Sp, Reals, Comma, Esc,
                    Open, Minus, D(1), Sp, Le, Sp, Varepsilon, Sp, Land, Sp, Varepsilon, Sp, Le, Sp, D(1), Close,
                    Sp, Land, Sp, Kappa, Sp, Eq, Sp, Subscript(Kappa, Varepsilon), Close, Esc,
                    Iff, Esc,
                    Open, Forall, Sp, F.Id("g"), Comma, Sp, F.Id("h"), Comma, Sp, X, Comma, Sp, Y, Sp, InMacro, Sp,
                    Space, Comma, Esc,
                    Joint(Seq(F.Id("g"), Sp, X, Sp, F.Id("h")), Seq(F.Id("g"), Sp, Y, Sp, F.Id("h"))), Sp, Eq, Sp,
                    Joint(X, Y), Close, Sp, Land, Esc,
                    Open, Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Naturals, Comma, Esc,
                    Forall, Sp, F.Id("p"), Colon, Operatorname, Grp(F.Id("Fin")), Sp, F.Id("n"), Sp, To, Sp, Space,
                    Comma, Esc,
                    Forall, Sp, F.Id("c"), Colon, Operatorname, Grp(F.Id("Fin")), Sp, F.Id("n"), Sp, To, Sp, Reals,
                    Comma, Esc,
                    D(0), Sp, Le, Sp,
                    Subscript(Sum, F.Id("i")), Subscript(Sum, F.Id("j")), Sp,
                    Subscript(F.Id("c"), F.Id("i")), Subscript(F.Id("c"), F.Id("j")), Sp,
                    Joint(Subscript(F.Id("p"), F.Id("i")), Subscript(F.Id("p"), F.Id("j"))), Close, Sp, Land, Esc,
                    Open, Forall, Sp, V, Sp, InMacro, Sp, Unit, Comma, Esc,
                    Joint(D(1), Pair(V, D(1))), Sp, Eq, Sp, Single(D(1), V), Close, Sp, Land, Esc,
                    Open, Forall, Sp, V, Sp, InMacro, Sp, Unit, Comma, Esc,
                    Joint(D(1), Pair(D(1), V)), Sp, Eq, Sp, Single(D(1), V), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A real function kappa of two pairs of unit quaternions is the joint reading "
                        + "kappa_epsilon(x, y) = k(x1, y1) k(x2, y2) + epsilon (1 - k(x1, y1))(1 - k(x2, y2)) "
                        + "for a unique parameter -1 <= epsilon <= 1 exactly when it is invariant under "
                        + "two-sided translation, has nonnegative finite Gram forms, and reads the pair "
                        + "(1, 1) against (v, 1) and against (1, v) as the single-cell reading k(1, v), "
                        + "where k(u, v) = (1 + inner(u, v))/2. Translation acts componentwise on pairs, by "
                        + "the product group structure, and 1 is the pair (1, 1). The theorem identifies "
                        + "the marginal readings of two cells with the family kappa_epsilon, whose Gram "
                        + "forms, least value and least feature ranks are described for the two-cell "
                        + "reading; in terms of the fair law c of the marginal reading the parameter is "
                        + "epsilon = 4 c(empty set) - 1.")),
                    Paragraph(Text(
                        "Read as a function of configurations of two cells, kappa is then a marginal "
                        + "reading, so it is the mixture of a unique fair law c on the four sets of cells. "
                        + "The four fairness conditions give c(empty set) = c({1, 2}) = (1 + epsilon)/4 "
                        + "and c({1}) = c({2}) = (1 - epsilon)/4 with epsilon = 4 c(empty set) - 1, and "
                        + "nonnegativity of the weights is -1 <= epsilon <= 1. The overlap expansion of "
                        + "the joint reading identifies this mixture with kappa_epsilon. Conversely, for "
                        + "-1 <= epsilon <= 1 the joint reading has nonnegative Gram forms by the Gram "
                        + "criterion, is translation invariant because the single-cell reading is, and "
                        + "reads (1, 1) against (v, 1) as k(1, v) because k(1, 1) = 1. The parameter is "
                        + "the value of kappa_epsilon at a configuration and its joint flip, so it is "
                        + "unique.")),
                    Paragraph(Text(
                        "Each condition on the right is needed. The joint reading with epsilon = 2 is "
                        + "invariant and satisfies both base-point conditions, but it has a negative Gram "
                        + "form at the four sign configurations (1, 1), (1, -1), (-1, 1) and (-1, -1), "
                        + "because its expansion has the negative weight (1 - 2)/4 = -1/4 on each "
                        + "single cell. Right invariance cannot be dropped: the function "
                        + "1/4 + (inner(x1, y1) + inner(x2, y2))/4 + inner(x1 x2^(-1), y1 y2^(-1))/4 is "
                        + "invariant under left translation, has nonnegative Gram forms and satisfies "
                        + "both base-point conditions, but it is not invariant under right translation "
                        + "and is not a joint reading. Replacing the last term by "
                        + "inner(x1^(-1) x2, y1^(-1) y2)/4 gives the same failure for left invariance. "
                        + "The function k(x2, y2) is invariant, has nonnegative Gram forms and reads "
                        + "(1, 1) against (1, v) as k(1, v), but it reads (1, 1) against (v, 1) as one; "
                        + "k(x1, y1) fails the other base-point condition in the same way. These "
                        + "examples are checked by hand and are not part of the formal statement."))),
                DescribeRole.Theorem))));
}
