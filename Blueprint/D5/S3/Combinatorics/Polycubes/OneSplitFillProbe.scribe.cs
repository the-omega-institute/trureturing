using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class OneSplitFillProbeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polycubes/OneSplitFillProbe.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A reachable ten-axis rectangle requires two nonconstant gap classes at its optimal ordered probe.",
        H("Two Gap Classes Can Require Split Probes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("one-split-fill-claim"),
                DeclarationHandle.Create(Module + "claim"),
                H("The one-split claim"),
                StatementSource.FromAuthor(Claim()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In the claim C, for natural left and right margins let B be the k bilateral axes and A the "
                    + "feasible sign family at coarse distance D. The enumeration e ranges over "
                    + "bijections from k ordered positions to B in nondecreasing order of absolute "
                    + "margin gap. The fine index on each axis ranges from zero through r. "
                    + "The aligned coordinate is r minus twice the fine index if the right margin "
                    + "is at least the left margin, and twice the index minus r otherwise. "
                    + "Nonnegative and Ordered require the aligned coordinates to be nonnegative and "
                    + "nondecreasing along e. OneSplit requires any two nonconstant equal-gap pairs "
                    + "to have the same gap. The score M is the minimum dot product of the aligned probe "
                    + "with the aligned feasible direction signs, and P is the maximum over the full fine grid."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("one-split-fill-refutation"),
                DeclarationHandle.Create(Module + "result"),
                H("One split class can miss the optimum"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("C")))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use ten bilateral axes, left margins all one and right margins three, three, "
                        + "eleven four times, twelve twice and forty-three twice. The distance is 108 "
                        + "and the radius is 10. A feasible positive set must carry gap weight at "
                        + "least 98. The aligned coordinates zero, two six times, four, ten, ten "
                        + "attain a minimum score of twelve.")),
                    Paragraph(Text(
                        "Four feasible positive sets certify the upper bounds. Number the axes "
                        + "from zero. The first two sets are {0, 1, 2, 8, 9} and {2, 3, 4, 5, 6, 7, 8}. "
                        + "The other two are {2, 3, 8, 9} and {0, 1, 2, 3, 4, 6, 7, 8}. "
                        + "For a nonnegative ordered probe, halve the even coordinates to get "
                        + "integers from zero through five. The inequalities from these four "
                        + "sets give score at most twelve. Any score above ten forces unequal "
                        + "halved coordinates on axes zero and one and on axes six and seven. "
                        + "Their two margin gaps are distinct. The original ordered-probe result "
                        + "identifies the sorted optimum with the full-grid optimum. The one-split bound applies "
                        + "to all ordered nonnegative probes, which includes the one-split balanced profiles.")),
                    Paragraph(Text(
                        "The full-grid comparison uses the Lean theorem ordered_fill_probe. The rectangular "
                        + "timing model and its grouped sign-count recurrence are stated in the "
                        + "[published chapter](https://github.com/the-omega-institute/trureturing-books/blob/"
                        + "6d4c25273cdafb6629ab661ff81b67404f69791b/books/quantum-geometry/en/"
                        + "ch38-s48-fractal-isomorphic-hierarchy-and-1to2-spatiotemporal-renormalization.md"
                        + "#thm-ch38-cooperative-fill-gap-count)."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Claim()
    {
        var l = F.Id("L");
        var u = F.Id("U");
        var d = F.Id("d");
        var k = F.Id("k");
        var a = F.Id("A");
        var b = F.Id("B");
        var distance = F.Id("D");
        var r = F.Id("r");
        var e = F.Id("e");
        var t = F.Id("t");
        var nats = Seq(Mathbb, Grp(F.Id("N")));
        var margins = new Formula.Power(nats, d);
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, d, Comma, Sp, k, Sp, InMacro, Sp, nats, Comma, Sp,
                Forall, Sp, l, Comma, Sp, u, Sp, InMacro, Sp, margins, Comma, Sp,
                Forall, Sp, distance, Comma, Sp, r, Sp, InMacro, Sp, nats, Comma),
            Seq(Forall, Sp, e, Sp, InMacro, Sp, Apply("Enum", b), Comma, Sp,
                k, Sp, Le, Sp, distance, Sp, Land, Sp, Apply("Nonempty", a), Sp,
                Rightarrow),
            Seq(Exists, Sp, t, Colon, Sp, b, Sp, To, Sp, Apply("Fin", Seq(r, Plus, D(1))),
                Comma, Sp, Apply("Nonnegative", t), Sp, Land, Sp, Apply("Ordered", t, e), Sp,
                Land, Sp, Apply("OneSplit", t), Sp, Land, Sp, Apply("M", t), Sp, Eq, Sp, Apply("P", r))
        ]));
    }
}
