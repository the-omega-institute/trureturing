using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingRangeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingRange.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Unit { get; } = Seq(Operatorname, Grp(F.Id("unitary")), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula FinN { get; } = Seq(Operatorname, Grp(F.Id("Fin")), Sp, N);

    private static Formula Cells { get; } = Seq(FinN, Sp, To, Sp, Unit);

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula A { get; } = F.Id("A");

    private static Formula Flip(Formula set) =>
        Seq(Operatorname, Grp(F.Id("signFlip")), Open, set, Close);

    private static Formula Marginal(Formula reading) =>
        Seq(Operatorname, Grp(F.Id("IsMarginalReading")), Open, reading, Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The set of values of a marginal reading of at least one unit-quaternion cell is the closed "
        + "interval from its least flip value to one.",
        H("Values of a marginal reading"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-range"),
                DeclarationHandle.Create(Prefix + "range_eq_Icc"),
                H("The values fill an interval"),
                StatementSource.FromAuthor(Disp(Seq(
                    D(1), Sp, Le, Sp, N, Sp, Implies, Sp,
                    Marginal(Kappa), Sp, Implies, Esc,
                    OpenBrace, Kappa, Pair(X, Y), Sp, Mid, Sp, X, Comma, Sp, Y, Colon, Cells, CloseBrace,
                    Sp, Eq, Sp, OpenBracket,
                    Subscript(Min, Seq(A, Sp, Subseteq, Sp, FinN)), Sp, Kappa, Pair(D(1), Flip(A)),
                    Comma, Sp, D(1), CloseBracket))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For at least one cell, the set of all values kappa(x, y) of a marginal reading "
                        + "kappa, over all pairs of configurations, is exactly the closed interval from "
                        + "the least flip value m, the least of the 2^N values kappa(1, signFlip(A)), "
                        + "to 1.")),
                    Paragraph(Text(
                        "The hypothesis N >= 1 is needed. For N = 0 there is one configuration, the "
                        + "marginal condition is empty, and a marginal reading is any nonnegative "
                        + "constant c. Its set of values is {c}, and both ends of the set of values "
                        + "coincide with c, so the interval from c to 1 is wrong for every c other "
                        + "than 1.")),
                    Paragraph(Text(
                        "Every configuration reads against itself as 1, by the marginal condition in one "
                        + "cell, so the two-point Gram form with coefficients 1 and -1 gives "
                        + "kappa(x, y) <= 1. The least value m comes from the least-value theorem of "
                        + "the marginal reading module. The reading is continuous, being a finite sum "
                        + "of products of continuous single-cell readings, and the space of pairs of "
                        + "configurations is connected, so by the intermediate value theorem every "
                        + "value between m and 1 is attained.")),
                    Paragraph(Text(
                        "Example, checked by hand and not part of the formal statement: for two cells "
                        + "and the family of readings k_1 k_2 + eps (1 - k_1)(1 - k_2) with -1 <= eps <= 1, "
                        + "the flip values are 1, 0, 0 and eps, so the least flip value is min(0, eps) "
                        + "and the values are the interval from min(0, eps) to 1."))),
                DescribeRole.Theorem))));
}
