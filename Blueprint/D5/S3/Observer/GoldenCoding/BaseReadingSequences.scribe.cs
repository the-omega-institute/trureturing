using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.GoldenCoding;

internal sealed class BaseReadingSequencesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Observer/GoldenCoding/BaseReadingSequences.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a base above one, a sequence of floor readings, any two of which come from a common number, is "
        + "the reading sequence of one number or a limit of reading sequences from the left.",
        H("Classification of Reading Sequences in a Base Above One"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("base-reading-sequence"),
                DeclarationHandle.Create(Module + "readingSequence"),
                H("Reading sequence"),
                StatementSource.FromAuthor(Disp(Seq(At(Reads(x), l), Eq, Floor(l, x)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The base β and the number x are nonnegative real numbers and the level l is a natural number. "
                    + "The number ⌊β^l·x⌋ is the reading of x at level l. For β > 0 it equals n exactly when x lies "
                    + "in the cell [n/β^l, (n+1)/β^l), which contains its left end and not its right end. The base β "
                    + "is fixed and is left out of the notation."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("base-pairwise-consistent"),
                DeclarationHandle.Create(Module + "PairwiseConsistent"),
                H("Pairwise consistency"),
                StatementSource.FromAuthor(Disp(Seq(
                    Consistent(n), Sp, Iff, Sp, Forall, Sp, k, Comma, Sp, l, Comma, Sp, Exists, Sp, y, Sp, Geq,
                    Sp, D(0), Comma, Sp, At(Reads(y), k), Eq, At(n, k), Sp, Land, Sp,
                    At(Reads(y), l), Eq, At(n, l)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The sequence n takes natural numbers as values. The number y may depend on the two levels. "
                    + "Asking this only for consecutive levels is weaker. In the golden base φ, a sequence that "
                    + "starts 0, 1, 3 can satisfy the condition at levels 0 and 1 and at levels 1 and 2, but not at "
                    + "levels 0 and 2: the first reading requires y < 1 and the third requires y ≥ 3/φ², which is "
                    + "larger than 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("base-left-reading-sequence"),
                DeclarationHandle.Create(Module + "leftReadingSequence"),
                H("Left reading sequence"),
                StatementSource.FromAuthor(Disp(Seq(
                    At(Left(x), l), Eq, Call("ceil", Seq(Beta, Caret, Grp(l), Sp, x)), Minus, D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Here ceil(t) is the least natural number that is at least t. Subtraction is taken in the "
                    + "natural numbers, so the entry is 0 when β^l·x = 0. If β^l·x is a "
                    + "positive natural number, the entry is one less than the reading of x. If β^l·x is not a "
                    + "natural number, the entry equals the reading."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("base-lowered-reading-sequence"),
                DeclarationHandle.Create(Module + "loweredReadingSequence"),
                H("Lowered reading sequence"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(At(Lowered(l, m), l), Eq, m, Minus, D(1), Comma),
                    Seq(At(Lowered(l, m), k), Eq, At(Reads(Boundary()), k), Sp, Open, k, Sp, Neq, Sp, l, Close),
                ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For β > 0 the reading sequence of m/β^l has the entry m at level l. The lowered sequence "
                    + "replaces this one entry by m−1 and keeps all others. For m = 0 the subtraction gives 0 and "
                    + "nothing changes."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("base-left-limit"),
                DeclarationHandle.Create(Module + "eventually_reading_eq_left"),
                H("Readings just to the left of a number"),
                StatementSource.FromAuthor(LeftLimit()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here β, x and y are nonnegative real numbers, k is a natural number and U is a "
                        + "neighbourhood of x. No condition on β is needed. For x = 0 there is no y < x and the "
                        + "statement is empty. For x > 0, intersecting finitely many neighbourhoods shows that every "
                        + "finite part of left(x) is read off all numbers just to the left of x.")),
                    Paragraph(Text(
                        "If β^k·x > 0, then left(x) at level k is the largest natural number c with c < β^k·x, and "
                        + "β^k·x ≤ c+1. By continuity c < β^k·y < c+1 for all y < x close to x. Mathlib has the "
                        + "corresponding left limit of the integer-valued floor, under the name "
                        + "tendsto_floor_left_pure_ceil_sub_one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("base-classification"),
                DeclarationHandle.Create(Module + "pairwiseConsistent_classification"),
                H("Classification for every base above one"),
                StatementSource.FromAuthor(Classification()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The numbers x and y are nonnegative real numbers and n is a sequence of natural numbers. "
                        + "Grid(x) means that β^l·x is a natural number for some level l. Integer bases are "
                        + "included.")),
                    Paragraph(Text(
                        "If n is pairwise consistent, the left end of every cell n(k)/β^k is at most the right end "
                        + "of every other. The supremum x of the left ends therefore satisfies "
                        + "n(l) ≤ β^l·x ≤ n(l)+1 at every level. The powers of β are unbounded, so only one number "
                        + "satisfies all these inequalities.")),
                    Paragraph(Text(
                        "If the right-hand inequality is strict at every level, n is the reading sequence of x. "
                        + "Otherwise β^l·x = n(l)+1 at some level l. A number y that realises the entries at levels "
                        + "k and l is then smaller than x, so n(k) ≤ β^k·y < β^k·x for every k, and n = left(x). At "
                        + "such an x the reading at level l is n(l)+1, so left(x) is not the reading sequence of x, "
                        + "and uniqueness of the common point excludes every other number.")),
                    Paragraph(Text(
                        "The condition β > 1 is needed. For β = 1 all numbers in [0, 1) have the same reading "
                        + "sequence. The condition Grid(x) is needed too: without it left(x) is the reading sequence "
                        + "of x."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("base-classification-irrational-powers"),
                DeclarationHandle.Create(Module + "pairwiseConsistent_classification_of_irrational_pow"),
                H("Classification for a base with irrational powers"),
                StatementSource.FromAuthor(IrrationalClassification()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The variables k, l and m are natural numbers. If β^k·x = a and β^l·x = b are natural "
                        + "numbers with x > 0 and k < l, then β^(l−k) = b/a is rational. So under the hypothesis "
                        + "β^l·x is a natural number for at most one level. At x = m/β^l with m ≥ 1 this is the "
                        + "level l, and left(x) differs from the reading sequence of x in this one entry. The "
                        + "statement then follows from the classification for every base above one.")),
                    Paragraph(Text(
                        "The condition m ≥ 1 is needed. For m = 0 the subtraction gives 0, so lowered(l, 0) is the "
                        + "reading sequence of 0 for every l. It would then be the reading sequence of a number, and "
                        + "the pair (l, m) would not be unique.")),
                    Paragraph(Text(
                        "The irrationality is needed as well. In base 2 the number 1 has a natural multiple at every "
                        + "level, and left(1) differs from its reading sequence at every level.")),
                    Paragraph(
                        Text("The golden ratio satisfies both hypotheses. The irrationality of its positive powers is "),
                        Ref("D5/S3/Observer/GoldenCoding/GoldenRationalShellRigidity"
                            + ".golden_ratio_positive_power_irrational"),
                        Text(". So the theorem describes all pairwise consistent sequences of golden readings "
                            + "⌊φ^l·x⌋. That these readings determine x is also contained in "),
                        Ref("D5/S3/Observer/GoldenCoding/ZeckendorfRealThread.zeckendorf_real_thread_injective"),
                        Text("."))),
                DescribeRole.Theorem))));

    private static readonly Formula x = F.Id("x");
    private static readonly Formula y = F.Id("y");
    private static readonly Formula u = F.Id("U");
    private static readonly Formula k = F.Id("k");
    private static readonly Formula l = F.Id("l");
    private static readonly Formula m = F.Id("m");
    private static readonly Formula n = F.Id("n");

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula At(Formula sequence, Formula level) =>
        new Formula.Subscript(sequence, level);

    private static Formula Floor(Formula level, Formula value) =>
        Seq(Lfloor, Beta, Caret, Grp(level), Sp, value, Rfloor);

    private static Formula Reads(Formula value) => Call("read", value);

    private static Formula Left(Formula value) => Call("left", value);

    private static Formula Lowered(Formula level, Formula entry) => Call("lowered", level, entry);

    private static Formula Grid(Formula value) => Call("Grid", value);

    private static Formula Consistent(Formula sequence) => Call("PairwiseConsistent", sequence);

    private static Formula Boundary() => Seq(m, Slash, Beta, Caret, Grp(l));

    private static Formula LeftLimit() => Disp(Seq(
        Forall, Sp, Beta, Comma, Sp, x, Comma, Sp, k, Comma, Sp,
        Exists, Sp, u, Sp, InMacro, Sp, Mathcal, Grp(F.Id("N")), Open, x, Close, Comma, Sp,
        Forall, Sp, y, Sp, InMacro, Sp, u, Comma, Sp, y, Sp, Lt, Sp, x, Sp, Rightarrow, Sp,
        At(Reads(y), k), Eq, At(Left(x), k)));

    private static Formula IsReading(params Formula[] quantifier) =>
        Seq([.. quantifier, Sp, x, Comma, Sp, Reads(x), Eq, n]);

    private static Formula IsLeft(params Formula[] quantifier) =>
        Seq([.. quantifier, Sp, x, Comma, Sp, x, Sp, Gt, Sp, D(0), Sp, Land, Sp, Grid(x), Sp, Land, Sp,
            Left(x), Eq, n]);

    private static Formula IsLowered(params Formula[] quantifier) =>
        Seq([.. quantifier, Sp, Open, l, Comma, m, Close, Comma, Sp, m, Sp, Geq, Sp, D(1), Sp, Land, Sp,
            Lowered(l, m), Eq, n]);

    private static Formula BaseAboveOne() => Seq(Beta, Sp, Gt, Sp, D(1));

    private static Formula AllReadings() =>
        Seq(Open, Forall, Sp, x, Comma, Sp, Consistent(Reads(x)), Close, Sp, Land);

    private static Formula Alternative(Func<Formula[], Formula> first, Func<Formula[], Formula> second) =>
        Seq(Open, Open, first([Exists, F.Bang]), Close, Sp, Land, Sp,
            Neg, Open, second([Exists]), Close, Close);

    private static Formula Classification() => Disp(new Formula.Aligned([
        Seq(Grid(x), Sp, Colon, Leftrightarrow, Sp, Exists, Sp, l, Comma, Sp, m, Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("N")), Comma, Sp, Beta, Caret, Grp(l), Sp, x, Eq, m),
        Seq(Forall, Sp, BaseAboveOne(), Comma),
        AllReadings(),
        Seq(Open, Forall, Sp, x, Sp, Gt, Sp, D(0), Comma, Sp, Consistent(Left(x)), Close, Sp, Land),
        Seq(Open, Forall, Sp, x, Sp, Gt, Sp, D(0), Comma, Sp, Grid(x), Sp, Rightarrow, Sp,
            Forall, Sp, y, Comma, Sp, Reads(y), Sp, Neq, Sp, Left(x), Close, Sp, Land),
        Seq(Forall, Sp, n, Comma, Sp, Consistent(n), Sp, Rightarrow),
        Seq(Alternative(IsReading, IsLeft), Sp, Lor),
        Alternative(IsLeft, IsReading),
    ]));

    private static Formula IrrationalClassification() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, BaseAboveOne(), Comma, Sp,
            Open, Forall, Sp, k, Sp, Geq, Sp, D(1), Comma, Sp, Call("Irrational", Seq(Beta, Caret, Grp(k))),
            Close, Sp, Rightarrow),
        AllReadings(),
        Seq(Open, Forall, Sp, l, Comma, Sp, m, Comma, Sp, m, Sp, Geq, Sp, D(1), Sp, Rightarrow, Sp,
            Consistent(Lowered(l, m)), Sp, Land, Sp,
            Forall, Sp, x, Comma, Sp, Reads(x), Sp, Neq, Sp, Lowered(l, m), Close, Sp, Land),
        Seq(Forall, Sp, n, Comma, Sp, Consistent(n), Sp, Rightarrow),
        Seq(Alternative(IsReading, IsLowered), Sp, Lor),
        Alternative(IsLowered, IsReading),
    ]));
}
