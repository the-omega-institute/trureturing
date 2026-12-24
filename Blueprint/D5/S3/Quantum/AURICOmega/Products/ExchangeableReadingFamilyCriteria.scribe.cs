using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class ExchangeableReadingFamilyCriteriaDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyCriteria.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Unit { get; } = Seq(Op("unitary"), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula N { get; } = F.Id("N");

    private static Formula NPlusOne { get; } = Seq(N, Sp, Plus, Sp, D(1));

    private static Formula Q { get; } = F.Id("q");

    private static Formula K { get; } = F.Id("k");

    private static Formula Size { get; } = F.Id("s");

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula Family { get; } = F.Id("f");

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Measures { get; } = Seq(Op("Measure"), Open, Reals, Close);

    private static Formula Configs(Formula cells) => Seq(Op("Fin"), Sp, cells, Sp, To, Sp, Unit);

    private static Formula Member(Formula cells) => Subscript(Family, cells);

    private static Formula Mass(Formula set) => Seq(Mu, Open, set, Close);

    private static Formula Finite { get; } = Seq(Mass(Reals), Sp, Lt, Sp, Infty);

    private static Formula Carried { get; } =
        Seq(Mass(Seq(Reals, Sp, Setminus, Sp, OpenBracket, Minus, D(1), Comma, Sp, D(1), CloseBracket)),
            Sp, Eq, Sp, D(0));

    private static Formula PositiveMass { get; } =
        Seq(D(0), Sp, Lt, Sp, Mass(Seq(Open, Minus, D(1), Comma, Sp, D(1), Close)));

    private static Formula Moment { get; } =
        Seq(Int, Sp, Superscript(Q, K), Sp, F.Id("d"), Mu, Open, Q, Close);

    private static Formula PositiveWeight { get; } =
        Seq(D(0), Sp, Lt, Sp, Op("momentWeight"),
            Open, K, Sp, Mapsto, Sp, Moment, Comma, Sp, N, Comma, Sp, Size, Close);

    private static Formula ForallMeasure { get; } =
        Seq(Forall, Sp, Mu, Sp, InMacro, Sp, Measures, Comma, Esc,
            Finite, Sp, Implies, Sp, Carried, Sp, Implies, Sp);

    private static Formula ForallCells { get; } = Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula ForallCellsAndSize { get; } =
        Seq(Forall, Sp, N, Comma, Sp, Size, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula ForallConfigs(Formula cells) =>
        Seq(Forall, Sp, X, Comma, Sp, Y, Colon, Configs(cells), Comma, Sp);

    private static Formula AfterOrder(Formula configuration) => Seq(configuration, Sp, Circ, Sp, SigmaLower);

    private static Formula FirstCells(Formula configuration) =>
        Seq(configuration, Sp, Circ, Sp, Op("castSucc"));

    private static Formula OrderClause { get; } =
        Seq(Open, ForallCells, Forall, Sp, SigmaLower, Sp, InMacro, Sp, Op("Perm"),
            Open, Op("Fin"), Sp, N, Close, Comma, Sp, ForallConfigs(N), Esc,
            Member(N), Pair(AfterOrder(X), AfterOrder(Y)), Sp, Eq, Sp, Member(N), Pair(X, Y), Close);

    private static Formula LastClause { get; } =
        Seq(Open, ForallCells, ForallConfigs(Seq(Open, NPlusOne, Close)), Esc,
            Subscript(X, N), Sp, Eq, Sp, Subscript(Y, N), Sp, Implies, Sp,
            Member(NPlusOne), Pair(X, Y), Sp, Eq, Sp, Member(N), Pair(FirstCells(X), FirstCells(Y)), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The weights that a finite measure on [-1, 1] gives to sets of cells are positive when the measure has mass "
        + "in (-1, 1), and for a set that is neither empty nor full only then. A family of marginal readings is "
        + "consistent exactly when it does not depend on the order of the cells and the last cell can be removed "
        + "when it is held equal.",
        H("Criteria for positive weights and for consistent families"),
        Blocks(
            Describe.Lean(DescribeId.Create("exchangeable-reading-family-criteria-weight-pos"),
                DeclarationHandle.Create(Prefix + "momentWeight_pos"),
                H("Positive weights of all sets of cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallMeasure, PositiveMass, Sp, Implies, Esc, ForallCellsAndSize, PositiveWeight))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here momentWeight(m, N, s) is the weight that a sequence m gives to one set of s among N "
                        + "cells, defined in the module on consistent families of marginal readings. For s <= N "
                        + "and the moments of mu it is the integral of ((1 + q)/2)^(N-s) ((1 - q)/2)^s. A measure "
                        + "is carried by [-1, 1] when the complement of [-1, 1] has measure zero.")),
                    Paragraph(Text(
                        "The integral is positive by the theorem on positive weights in the module on named "
                        + "members of the mixtures. The formula for moment weights on [-1, 1] and a power of two "
                        + "turn this into the statement. For s > N, where no set of s cells exists, the "
                        + "difference N - s is zero in Lean and the statement still holds."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-family-criteria-weight-pos-iff"),
                DeclarationHandle.Create(Prefix + "momentWeight_pos_iff"),
                H("When the weight of a set of cells is positive"),
                StatementSource.FromAuthor(Disp(Seq(
                    ForallMeasure, ForallCellsAndSize, Esc,
                    D(0), Sp, Lt, Sp, Size, Sp, Implies, Sp, Size, Sp, Lt, Sp, N, Sp, Implies, Esc,
                    Open, PositiveWeight, Sp, Iff, Sp, PositiveMass, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The weight of one set that is neither empty nor full already decides whether mu has mass "
                        + "in (-1, 1). If mu has no mass there, it sits on the two end points -1 and 1. The "
                        + "function (1 + q)^(N-s) (1 - q)^s vanishes at -1 because N - s > 0 and at 1 because "
                        + "s > 0, so the weight is zero. The other direction is the previous theorem.")),
                    Paragraph(Text(
                        "The condition 0 < s < N is needed. The measure with mass one half at -1 and at 1 has no "
                        + "mass in (-1, 1). For N = 1 both of its weights, s = 0 and s = 1, are one half. For every "
                        + "N >= 1 its weights at s = 0 and at s = N are one half as well. A nonzero measure can also "
                        + "have a weight zero at N = 1: the point mass at 1 has weight zero at s = 1. These examples "
                        + "are checked by hand and not part of the formal statement.")),
                    Paragraph(Text(
                        "For N >= 2 the case s = 1 and the previous theorem together show that all weights of sets "
                        + "of N cells are positive exactly when mu has mass in (-1, 1)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchangeable-reading-family-criteria-consistent-iff-last"),
                DeclarationHandle.Create(Prefix + "isConsistentFamily_iff_last"),
                H("Consistency from the order of the cells and the last cell"),
                StatementSource.FromAuthor(Disp(Seq(
                    Op("IsConsistentFamily"), Open, Family, Close, Sp, Iff, Esc,
                    Open, ForallCells, Op("IsMarginalReading"), Open, Member(N), Close, Close, Sp, Land, Esc,
                    OrderClause, Sp, Land, Esc, LastClause))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The family f has one real function f_N of two configurations of N unit-quaternion cells "
                        + "for every N. The cells of a configuration of N + 1 cells are numbered from 0 to N, and "
                        + "castSucc lists the first N of them. The definition of a consistent family asks that a "
                        + "cell in any position can be removed when it is held equal. Here this is asked for the "
                        + "last cell only, and independence of the order of the cells is added.")),
                    Paragraph(Text(
                        "Suppose that the three conditions on the right hold and that x and y agree in cell a. "
                        + "There is a permutation that puts cell a in the last place and keeps the order of the "
                        + "other cells. It does not change the reading, and then the last cell can be removed. "
                        + "What remains are the other N cells in their order, as the definition asks. In the other "
                        + "direction, the first condition is part of the definition, the last one is the "
                        + "definition for the last cell, and independence of the order is proved in the module on "
                        + "consistent families of marginal readings.")),
                    Paragraph(Text(
                        "None of the three conditions follows from the other two. The family f_N = 0 fails only "
                        + "the first. The family that shows, in the module on consistent families, why any position "
                        + "is needed fails only the second. The product readings with the tensor reading in place "
                        + "of the member of two cells fail only the third: for three cells with the last one held "
                        + "equal, the product reading of the first two cells remains, not their tensor reading. "
                        + "These examples are checked by hand and not part of the formal statement.")),
                    Paragraph(Text(
                        "The rank of a member also recognizes the tensor reading. For a consistent family and "
                        + "N >= 2, a feature map into a real Euclidean space of dimension 1 + 4^N exists exactly "
                        + "when f_N is the tensor reading. This follows from the least feature dimension of the "
                        + "members and the criterion for the tensor reading in the module on members of consistent "
                        + "families, because 1 + 4^N < 5^N. It is not a separate theorem here."))),
                DescribeRole.Theorem))));
}
