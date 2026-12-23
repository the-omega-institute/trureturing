using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class Klein64RationalPureReachabilityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank-one rational preparations have a three-square reachability criterion. "
        + "Preparations of rank at most two attain the full rational density-input image.",
        H("Rational preparation ranks for the Klein64 channel"),
        Blocks(
            Paragraph(Text(
                "Write S(x,z) for the two-by-two sheet matrix with diagonal entries "
                + "(1+z)/2 and (1−z)/2 and off-diagonal entries x/2. "
                + "The full output output(x,z) is S(x,z) tensored with I₄/4. "
                + "Each step scales x by r and reverses z. The input M and target N are "
                + "rational eight-by-eight matrices, and the depth is n = k + 1 for a "
                + "natural number k. The formulas use the algebraic map step for rational r. "
                + "The source's physical channel application uses 0 ≤ r ≤ 1.")),
            Describe.Lean(
                DescribeId.Create("rational-pure-sheet-marginal"),
                DeclarationHandle.Create(Module + "rational_pure_sheet_marginal"),
                H("Rational pure-state sheet marginal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Normalize the outer product of a nonzero rational eight-vector by its squared norm. "
                    + "For rational x and z, the partial trace over the four payload coordinates equals the full matrix S(x,z) "
                    + "for some such vector exactly when 1 − x² − z² is a sum of three rational squares."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rank-one-reachability"),
                DeclarationHandle.Create(Module + "rank_one_reachability"),
                H("Exact rank-one reachability"),
                StatementSource.FromAuthor(RankOneFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A positive semidefinite rational matrix of trace one and rank one is "
                        + "the outer product of a nonzero rational vector with itself divided "
                        + "by its squared length. A nonzero diagonal pivot gives a rational "
                        + "column spanning the matrix.")),
                    Paragraph(Text(
                        "Identify the vector's two rows with quaternions v and w. If d is the sum "
                        + "of their squared norms, the sheet coordinates are twice the real part "
                        + "of w times the conjugate of v divided by d, and the difference of the "
                        + "squared norms divided by d. The three normalized imaginary coordinates "
                        + "complete the five squares to one. Conversely the quaternion pair with "
                        + "rows (1+z,0,0,0) and (x,i,j,l) realizes a solution, with the pair (0,1) "
                        + "covering z = −1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("strict-mixed-pure"),
                DeclarationHandle.Create(Module + "strict_mixed_pure"),
                H("A target requiring a mixed input"),
                StatementSource.FromAuthor(StrictFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For the algebraic map with r nonzero, the target with X = 3rⁿ/4 and Z = 0 pulls back to "
                    + "(3/4,0). The disk criterion gives a density input. The rank-one criterion "
                    + "would express 7/16 as three rational squares. Multiplying each square "
                    + "root by four would express seven as three rational squares. For 0 < r ≤ 1, "
                    + "this gives the source's mixed-input separation within the physical channel."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zero-retention-segment"),
                DeclarationHandle.Create(Module + "zero_retention_segment"),
                H("Rank-one reachability at zero retention"),
                StatementSource.FromAuthor(SegmentFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At r = 0 the first coordinate is erased. For each rational Z with Z² ≤ 1, "
                    + "choose the input z = (−1)ⁿ Z. Four rational squares represent 1−Z². "
                    + "Assign one of them to the discarded coordinate x and the other three "
                    + "to the rank-one criterion. Both endpoints occur."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rank-at-most-two-suffices"),
                DeclarationHandle.Create(Module + "rank_at_most_two_suffices"),
                H("Rank at most two gives the full image"),
                StatementSource.FromAuthor(RankTwoFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each disk point, take the matrix with entry S(x,z)_{st}/4 at "
                    + "((s,i),(t,j)) for every payload pair i,j. Its sheet trace is S(x,z), "
                    + "it is positive semidefinite of trace one, and pulling back along the "
                    + "two-valued sheet projection gives rank at most two. The target above "
                    + "therefore has minimum input rank two for the algebraic map at each nonzero r, "
                    + "and in the physical channel for 0 < r ≤ 1."))),
                DescribeRole.Theorem))));

    private static readonly Formula R = F.Id("r");
    private static readonly Formula N = F.Id("N");
    private static readonly Formula M = F.Id("M");
    private static readonly Formula Depth = Seq(F.Id("k"), Plus, D(1));
    private static readonly Formula Rational = Seq(Mathbb, Grp(F.Id("Q")));

    private static Formula Call(string name, params Formula[] args) =>
        Seq(Operatorname, Grp(F.Id(name)), Open, Seq(args), Close);

    private static Formula Square(Formula x) => Seq(x, Caret, Grp(D(2)));
    private static Formula Power(Formula x) => Seq(x, Caret, Grp(Depth));
    private static Formula Output(Formula x, Formula z) => Call("output", x, Comma, z);

    private static Formula Reach(Formula r, Formula target, params Formula[] rank) =>
        Seq(Open, Exists, Sp, M, Comma, Sp, Call("PSD", M), Sp, Land, Sp, Call("tr", M), Eq, D(1),
            Seq(rank), Sp, Land, Sp, Open, Operatorname, Grp(F.Id("step")), Underscore, Grp(r), Close,
            Caret, Grp(Circ, Open, Depth, Close), Open, M, Close, Eq, target, Close);

    private static Formula RankOne(Formula r, Formula target) =>
        Reach(r, target, Sp, Land, Sp, Call("rank", M), Eq, D(1));

    private static Formula RankOneFormula()
    {
        var x = F.Id("x");
        var z = F.Id("z");
        return Disp(Seq(Begin, Grp(F.Id("aligned")),
            Amp, RankOne(R, N), RowBreak,
            Amp, Leftrightarrow, Sp, Exists, Sp, x, Comma, z, Sp, InMacro, Sp, Rational, Comma, Sp,
            Open, Exists, Sp, F.Id("i"), Comma, F.Id("j"), Comma, F.Id("l"), Sp, InMacro, Sp, Rational,
            Comma, Sp, Square(x), Plus, Square(z), Plus, Square(F.Id("i")), Plus,
            Square(F.Id("j")), Plus, Square(F.Id("l")), Eq, D(1), Close, Sp, Land, RowBreak,
            Amp, Quad, Sp, N, Eq, Output(Seq(Power(R), x), Seq(Power(Seq(Open, Minus, D(1), Close)), z)),
            End, Grp(F.Id("aligned"))));
    }

    private static Formula StrictFormula()
    {
        var target = Output(Seq(Frac, Grp(D(3), Power(R)), Grp(D(4))), D(0));
        return Disp(Seq(R, Neq, D(0), Sp, Longrightarrow, Sp,
            Reach(R, target), Sp, Land, Sp, Neg, RankOne(R, target)));
    }

    private static Formula SegmentFormula()
    {
        var z = F.Id("Z");
        return Disp(Seq(RankOne(D(0), N), Sp, Leftrightarrow, Sp, Exists, Sp, z, Sp, InMacro, Sp, Rational,
            Comma, Sp, Square(z), Le, D(1), Sp, Land, Sp, N, Eq, Output(D(0), z)));
    }

    private static Formula RankTwoFormula() =>
        Disp(Seq(Reach(R, N), Sp, Leftrightarrow, Sp,
            Reach(R, N, Sp, Land, Sp, Call("rank", M), Le, D(2))));
}
