using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class BalancedFillProbeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polycubes/BalancedFillProbe.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An optimal ordered probe can keep coordinates on equal-gap axes within one parity step.",
        H("Balanced Probes Within Equal Margin Gaps"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("balanced-fill-probe"),
                DeclarationHandle.Create(Module + "balanced_fill_probe"),
                H("One-step balance within each margin gap"),
                StatementSource.FromAuthor(General()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix natural margins L and U on d axes, a nearest coarse distance D and radius r. "
                        + "The set B contains the k bilateral axes. The feasible sign family is A. "
                        + "An enumeration e in Enum(B) is a bijection from k ordered positions onto B, "
                        + "and GapOrdered(e) says their absolute margin gaps are nondecreasing. The fine "
                        + "indices t lie from zero through r. The score coordinate Y(t,i) is r minus twice "
                        + "the index when the right margin is at least the left margin. Otherwise it is "
                        + "twice the index minus r.")),
                    Paragraph(Text(
                        "The predicate Ordered(t,e) says these coordinates are nondecreasing along e. "
                        + "Balanced(t) says their absolute difference is at most two for every pair of axes "
                        + "having the same gap. The minimum dot product M(t) pairs the aligned probe "
                        + "coordinates with the aligned feasible direction signs, "
                        + "and P(r) is its maximum over all fine probes. Fill means that some set of whole "
                        + "source blocks inside the rectangle has nearest coarse distance exactly D and "
                        + "fills the target by tick n at width r plus one.")),
                    Paragraph(Text(
                        "Begin with an ordered optimal probe and minimize the sum of squared fine indices "
                        + "among the nonnegative, nondecreasing optimal probes in the aligned coordinates. "
                        + "If equal-gap axes differ "
                        + "by more than one fine index, take the last occurrence of the smaller index and "
                        + "the first occurrence of the larger index. All axes between them have the same "
                        + "gap. Move one index from the larger value to the smaller value. The two updated "
                        + "indices stay in order between their neighbors, and the score coordinates move "
                        + "two units within the same parity box.")),
                    Paragraph(Text(
                        "On axes with equal gaps, exchanging the two aligned direction signs preserves feasibility. "
                        + "When the move decreases an adverse sign's dot product, the exchanged sign at "
                        + "the original probe already gives a score no larger than the new one. Therefore "
                        + "the move cannot decrease the minimum. It strictly decreases the sum of squared "
                        + "indices, so a minimizing optimal probe permits no such move. Substitution of "
                        + "its attained grid score gives the exact tick criterion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("balanced-fill-probe-equality-claim"),
                DeclarationHandle.Create(Module + "claim"),
                H("The equal-coordinate claim"),
                StatementSource.FromAuthor(EqualityClaim()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The claim C says that in every rectangle with a feasible direction and D at least "
                    + "the number of bilateral axes, an optimal fine probe can have equal score coordinates "
                    + "on each class of equal absolute margin gaps. EqualOnTies(t) denotes this equality "
                    + "condition on the probe t."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("balanced-fill-probe-sharp"),
                DeclarationHandle.Create(Module + "result"),
                H("Equal entries on tied axes can miss the optimal score"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("C")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take four bilateral axes with left margins one, right margins two, two, three, three, "
                    + "and nearest distance eight. At radius two the probe with score coordinates zero, two, "
                    + "two, two attains minimum score two. If the first two coordinates are equal, their sum "
                    + "is a multiple of four. The feasible sign with both heavier axes positive and both lighter axes negative gives the upper "
                    + "bound four minus this sum. The two feasible signs with the first two axes and exactly one of "
                    + "the heavier axes positive have average score equal to the sum itself. Thus every "
                    + "probe with an equal first pair has score at most zero, disproving C. The exact timing "
                    + "criterion with unrestricted score two gives the least full-coverage tick "
                    + "twenty-one at width three."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula General()
    {
        var l = F.Id("L");
        var u = F.Id("U");
        var d = F.Id("d");
        var k = F.Id("k");
        var b = F.Id("B");
        var a = F.Id("A");
        var distance = F.Id("D");
        var radius = F.Id("r");
        var e = F.Id("e");
        var t = F.Id("t");
        var i = F.Id("i");
        var n = F.Id("n");
        var width = Seq(radius, Plus, D(1));
        var margins = new Formula.Power(Naturals(), d);
        var score = Apply("M", t);
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, d, Sp, InMacro, Sp, Naturals(), Comma, Sp, Forall, Sp,
                l, Comma, Sp, u, Sp, InMacro, Sp, margins, Comma, Sp, Forall, Sp,
                distance, Comma, Sp, radius, Sp, InMacro, Sp, Naturals(), Comma),
            Seq(k, Sp, Le, Sp, distance, Sp, Land, Sp, Apply("Nonempty", a), Sp, Rightarrow,
                Sp, Forall, Sp, e, Sp, InMacro, Sp, Apply("Enum", b), Comma, Sp,
                Apply("GapOrdered", e), Sp, Rightarrow),
            Seq(Exists, Sp, t, Colon, Sp, b, Sp, To, Sp, Apply("Fin", width), Comma, Sp,
                Open, Forall, Sp, i, Sp, InMacro, Sp, b, Comma, Sp,
                D(0), Sp, Le, Sp, Apply("Y", t, i), Close, Sp, Land, Sp,
                Apply("Ordered", t, e), Sp, Land, Sp, Apply("Balanced", t),
                Sp, Land, Sp, score, Sp, Eq, Sp, Apply("P", radius)),
            Seq(Land, Sp, Open, Forall, Sp, n, Sp, InMacro, Sp, Naturals(), Comma, Sp,
                Apply("Fill", l, u, width, distance, n), Sp, Leftrightarrow, Sp,
                D(2), Open, width, Close, distance, Plus, score, Sp, Le, Sp,
                D(2), n, Plus, k, radius, Close)
        ]));
    }

    private static Formula EqualityClaim()
    {
        var d = F.Id("d");
        var l = F.Id("L");
        var u = F.Id("U");
        var distance = F.Id("D");
        var radius = F.Id("r");
        var a = F.Id("A");
        var b = F.Id("B");
        var k = F.Id("k");
        var t = F.Id("t");
        var margins = new Formula.Power(Naturals(), d);
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, d, Sp, InMacro, Sp, Naturals(), Comma, Sp,
                Forall, Sp, l, Comma, Sp, u, Sp, InMacro, Sp, margins, Comma),
            Seq(Forall, Sp, distance, Comma, Sp, radius, Sp, InMacro, Sp, Naturals(), Comma,
                Sp, k, Sp, Le, Sp, distance, Sp, Land, Sp, Apply("Nonempty", a), Sp, Rightarrow),
            Seq(Exists, Sp, t, Colon, Sp, b, Sp, To, Sp,
                Apply("Fin", Seq(radius, Plus, D(1))), Comma, Sp,
                Apply("EqualOnTies", t), Sp, Land, Sp, Apply("M", t), Sp, Eq, Sp, Apply("P", radius))
        ]));
    }
}
