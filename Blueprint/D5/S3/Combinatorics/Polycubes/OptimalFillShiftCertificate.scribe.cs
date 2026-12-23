using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class OptimalFillShiftCertificateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One positive period and a finite prefix determine the eventual shifts of optimal fill time.",
        H("The Least Width Shift and the First Stabilization Width"),
        Blocks(Describe.Lean(
            DescribeId.Create("affine-tail-shift-certificate"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Polycubes/OptimalFillShiftCertificate.affine_shift_certificate"),
            H("A finite criterion for an affine tail recurrence"),
            StatementSource.FromAuthor(AffineCertificate()),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Let N be a natural-valued sequence with a positive shift q and constant gain c from width K. "
                + "Subtract c times the width from q times the value and extend one period from K to a cyclic word. "
                + "The least positive preserving shift p can be found among 1 through q. Let B be one more than "
                + "the last positive prefix width where the corrected value disagrees with the periodic extension, or one when they agree. "
                + "For any positive step r and starting width b, an affine recurrence with natural gain a "
                + "holds exactly when r is a multiple of p, b is at least B, and q a equals c r."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("polycube-least-fill-shift"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Polycubes/OptimalFillShiftCertificate.optimal_fill_shift_certificate"),
            H("Finite classification of shifts, gains and starting widths"),
            StatementSource.FromAuthor(Certificate()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix the rectangular wall-free whole-block model with coarse margins L and R, "
                    + "reachable nearest distance D at least the number k of bilateral axes, and least attainable full tick N. "
                    + "Let M be the least common multiple of 1 through (k+1) factorial, set q=2M and K=3kM+1, "
                    + "and put c=N(K+q)-N(K). The corrected integer sequence is H(w)=q N(w)-c w.")),
                Paragraph(Text(
                    "Use H on the q widths starting at K as a cyclic word, aligned with those same widths, "
                    + "and let T be its extension to every positive width. Let p be the least positive shift preserving "
                    + "the word and B the first positive width past every disagreement of H and T. "
                    + "When there are no disagreements, B is one. This uses integer ticks through K+q.")),
                Paragraph(Text(
                    "Any eventual width shift r with gain a has q a=c r by comparing its iterations with those of q. "
                    + "An eventual r-shift is a rotation of the tail word. If the recurrence starts at width b, each "
                    + "width from b onward can be shifted into the tail without changing H, so H already agrees with "
                    + "T from b onward. Conversely this agreement and the rotation give the recurrence. "
                    + "The period of the cyclic word divides every preserving shift. Evaluating at K gives divisibility "
                    + "of c r by q for such a shift."))),
            DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula AffineCertificate()
    {
        var n = F.Id("N");
        var k = F.Id("K");
        var q = F.Id("q");
        var c = F.Id("c");
        var p = F.Id("p");
        var b = F.Id("b");
        var onset = F.Id("B");
        var w = F.Id("w");
        var r = F.Id("r");
        var a = F.Id("a");
        return Disp(new Formula.Aligned([
            Seq(D(0), Sp, Lt, Sp, q, Sp, Land, Sp, Open, Forall, Sp, w, Comma, Sp,
                k, Sp, Le, Sp, w, Sp, Rightarrow, Sp, new Formula.Apply(n, [Seq(w, Plus, q)]),
                Eq, new Formula.Apply(n, [w]), Plus, c, Close, Sp, Rightarrow),
            Seq(Open, D(0), Sp, Lt, Sp, p, Sp, Land, Sp, Apply("Divides", p, q)),
            Seq(Land, Sp, Open, Forall, Sp, r, Comma, Sp, Apply("Divides", p, r), Sp, Rightarrow, Sp,
                Apply("Divides", q, Seq(c, r)), Close),
            Seq(Land, Sp, Open, Forall, Sp, r, Comma, Sp, b, Comma, Sp, a, Comma, Sp,
                D(0), Sp, Lt, Sp, r, Sp, Land, Sp, D(0), Sp, Lt, Sp, b, Sp, Rightarrow),
            Seq(Open, Open, Forall, Sp, w, Comma, Sp, b, Sp, Le, Sp, w, Sp, Rightarrow, Sp,
                new Formula.Apply(n, [Seq(w, Plus, r)]), Eq, new Formula.Apply(n, [w]), Plus, a, Close,
                Sp, Leftrightarrow, Sp, Apply("Divides", p, r), Sp, Land, Sp, onset, Sp, Le, Sp, b,
                Sp, Land, Sp, q, a, Eq, c, r, Close, Close, Close),
        ]));
    }

    private static Formula Certificate()
    {
        var l = F.Id("L");
        var rMargin = F.Id("R");
        var d = F.Id("D");
        var k = F.Id("k");
        var q = F.Id("q");
        var p = F.Id("p");
        var r = F.Id("r");
        var b = F.Id("b");
        var a = F.Id("a");
        var w = F.Id("w");
        var n = F.Id("N");
        var c = F.Id("c");
        var onset = F.Id("B");
        return Disp(new Formula.Aligned([
            Seq(k, Sp, Le, Sp, d, Sp, Land, Sp, Apply("FeasibleNonempty", l, rMargin, d), Sp, Rightarrow),
            Seq(Exists, Sp, n, Comma, Sp, Open, Apply("LeastFeasibleTicks", l, rMargin, d, n), Sp, Land,
                Sp, D(0), Sp, Lt, Sp, p, Sp, Land, Sp, Apply("Divides", p, q)),
            Seq(Land, Sp, Open, Forall, Sp, r, Comma, Sp, Apply("Divides", p, r), Sp, Rightarrow, Sp,
                Apply("Divides", q, Seq(c, r)), Close),
            Seq(Land, Sp, Open, Forall, Sp, r, Comma, Sp, b, Comma, Sp, a, Comma, Sp,
                D(0), Sp, Lt, Sp, r, Sp, Land, Sp, D(0), Sp, Lt, Sp, b, Sp, Rightarrow),
            Seq(Open, Open, Forall, Sp, w, Comma, Sp, b, Sp, Le, Sp, w, Sp, Rightarrow, Sp,
                new Formula.Apply(n, [Seq(w, Plus, r)]), Eq, new Formula.Apply(n, [w]), Plus, a, Close,
                Sp, Leftrightarrow, Sp, Apply("Divides", p, r), Sp, Land, Sp, onset, Sp, Le, Sp, b,
                Sp, Land, Sp, q, a, Eq, c, r, Close, Close, Close),
        ]));
    }
}
