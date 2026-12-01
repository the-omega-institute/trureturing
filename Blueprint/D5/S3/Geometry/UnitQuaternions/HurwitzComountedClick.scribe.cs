using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class HurwitzComountedClickDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Correlated native trigrams give the transported probes opposite click slopes on every common unit axis. The bound below applies to word laws whose slope on each route is constant over unit axes.",
        H("A common axis for the transported octant probes"),
        Blocks(Describe.Lean(
            DescribeId.Create("sharp-common-axis-click"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/HurwitzComountedClick.sharp_common_axis_click"),
            H("Sharp opposite click slopes for one finite word law shared by both routes and phase moments, with each route’s slope constant over all unit axes"),
            StatementSource.FromAuthor(Probabilities()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Start with a·i+b·j, where a²+b²=1. A quarter turn about −j sends i to k "
                    + "and fixes j. A quarter turn about k followed by one about i sends i to k and j to −i. "
                    + "Write each transported vector as a pure quaternion and conjugate the input direction by it. "
                    + "Take any finite set of phases with real weights summing to one. Within each phase average "
                    + "the readings for b and −b. The resulting bilinear reading on arbitrary axes is diagonal. "
                    + "With μ the weighted sum of b² and t=2μ−1, its diagonal is (−1,t,−t) on the direct route "
                    + "and (t,−1,−t) on the broken route.")),
                Paragraph(Text("Draw a uniform tetrahedral rotation R and independently draw a diagonal half turn Q "
                    + "about y with probability 2/3 or z with probability 1/3. On a common unit axis v, "
                    + "evaluate the diagonal reading on QRv and Rv. Each rotation on these two axes is a word "
                    + "of exactly two native quaternion conjugations. Convert the signed reading u to the click "
                    + "probability (1+u)/2 and erase the word. The two formulas hold for every real μ as affine "
                    + "identities. At μ=0 both click rates equal 5/9. Probability laws on phases give μ between zero and one.")),
                Paragraph(Text("More generally, choose any finite probability law on pairs of native words, "
                    + "with arbitrary lengths and the same weights at both phase moments. For each route "
                    + "suppose the click frequency at μ=1 minus the frequency at μ=0 is the same on every "
                    + "unit axis. Denote the differences by d_D and d_B. If they have opposite signs, their smaller absolute value "
                    + "is at most 2/9. The prepared pair attains the bound. To see it, sum the differences over "
                    + "the three coordinate axes. For each pair of tetrahedral rotations the first sum minus "
                    + "twice the second is at most two, in either order. Taking expectations preserves these "
                    + "inequalities. A positive slope and a negative slope both larger than 2/9 in magnitude "
                    + "would violate one of them."))),
            DescribeRole.Theorem))));

    private static Formula Probabilities()
    {
        var baseRate = Seq(Frac, Grp(D(5)), Grp(D(9)));
        var change = Seq(Frac, Grp(D(2), Mu), Grp(D(9)));
        var directSlope = Seq(Bar, F.Id("d"), Underscore, Grp(F.Id("D")), Bar);
        var brokenSlope = Seq(Bar, F.Id("d"), Underscore, Grp(F.Id("B")), Bar);
        return Disp(Seq(F.Id("p"), Underscore, Grp(F.Id("D")), Eq, baseRate, Plus, change,
            Comma, Quad, Sp, F.Id("p"), Underscore, Grp(F.Id("B")), Eq, baseRate, Minus, change,
            Comma, Quad, Sp, F.Id("d"), Underscore, Grp(F.Id("D")), F.Id("d"), Underscore, Grp(F.Id("B")),
            Lt, D(0), Rightarrow, Sp, Min, Open, directSlope, Comma, brokenSlope, Close, Le, Sp,
            Frac, Grp(D(2)), Grp(D(9))));
    }
}
