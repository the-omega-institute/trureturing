using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ComplementaryMarginOnsetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A family of complementary rectangles attains arbitrarily large first stabilization widths.",
        H("Exact Stabilization Widths in a Complementary Margin Family"),
        Blocks(Describe.Lean(
            DescribeId.Create("complementary-margin-profile"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Polycubes/ComplementaryMarginOnset.explicit_family_profile"),
            H("The centered grid score and affine shifts in the margin family"),
            StatementSource.FromAuthor(Profile()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "For each positive integer m, use m plus one bilateral axes. Each left margin is one. "
                    + "The first right margin is m plus one and each remaining right margin is two. "
                    + "Let D be twice m plus one and let k be m plus one. A is the sign family of "
                    + "the directions feasible at D. The function N gives the least attainable "
                    + "whole-block tick at every positive width.")),
                Paragraph(Text(
                    "The finite maximin score is denoted by G. Put e equal to zero for odd m and one "
                    + "for even m. The function C is zero at even radii and the negative of the maximum of "
                    + "m minus the radius and e at odd radii, with integer arithmetic. The first width "
                    + "K is m minus e. The least step p is one for odd m and two for even m.")),
                Paragraph(Text(
                    "Use positive signs for rightward choices and the centered coordinates r minus twice "
                    + "the probe indices. A feasible sign has positive first sign or has every tail sign positive. "
                    + "The minimum dot product is the smaller of the first coordinate minus the sum of "
                    + "absolute tail coordinates and its negative plus the sum of tail coordinates. "
                    + "In an odd box the first quantity is at most r minus m. The paired signs bound "
                    + "the score above by zero, and when m is even its dot products have odd parity. "
                    + "A probe with all tail coordinates one and leading coordinate the smaller of r and m minus e "
                    + "attains the bound. Reversing both signs and coordinates preserves the dot products, "
                    + "so the centered grid and affine classifiers apply. First widths in this family "
                    + "are unbounded as m increases through odd integers."))),
            DescribeRole.Theorem))));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Op(name), [.. args]);

    private static Formula At(Formula f, Formula x) => new Formula.Apply(f, [x]);

    private static Formula Profile()
    {
        var m = F.Id("m");
        var d = F.Id("D");
        var k = F.Id("k");
        var l = F.Id("L");
        var u = F.Id("U");
        var n = F.Id("N");
        var g = F.Id("G");
        var c = F.Id("C");
        var family = F.Id("A");
        var p = F.Id("p");
        var r = F.Id("r");
        var s = F.Id("s");
        var b = F.Id("b");
        var start = F.Id("B");
        var onset = F.Id("K");
        var a = F.Id("a");
        return Disp(new Formula.Aligned([
            Seq(D(0), Sp, Lt, Sp, m, Sp, Rightarrow, Sp, Apply("Nonempty", family), Sp, Land, Sp,
                Exists, Sp, n, Comma, Sp, Open, Apply("LeastFeasibleTicks", l, u, d, n)),
            Seq(Land, Sp, Open, Forall, Sp, r, Comma, Sp, At(g, r), Eq, At(c, r), Close),
            Seq(Land, Sp, Open, Forall, Sp, r, Comma, Sp, D(2), At(n, Seq(r, Plus, D(1))), Eq,
                D(2), Open, r, Plus, D(1), Close, d, Minus, k, r, Plus, At(c, r), Close),
            Seq(Land, Sp, Open, Forall, Sp, s, Comma, Sp, start, Comma, Sp, a, Comma, Sp,
                D(0), Sp, Lt, Sp, s, Sp, Land, Sp, D(0), Sp, Lt, Sp, start, Sp, Rightarrow),
            Seq(Open, Open, Forall, Sp, b, Comma, Sp, start, Sp, Le, Sp, b, Sp, Rightarrow, Sp,
                At(n, Seq(b, Plus, s)), Eq, At(n, b), Plus, a, Close, Sp, Leftrightarrow, Sp,
                Apply("Divides", p, s), Sp, Land, Sp, onset, Sp, Le, Sp, start, Sp, Land, Sp,
                D(2), a, Eq, Open, D(2), d, Minus, k, Close, s, Close, Close, Close),
        ]));
    }
}
