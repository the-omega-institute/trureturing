using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class OrderedFillProbeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nonnegative probes ordered by margin gap attain the exact cooperative fill score.",
        H("Ordered Probes for Cooperative Fill"),
        Blocks(Describe.Lean(
            DescribeId.Create("ordered-fill-probe"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Polycubes/OrderedFillProbe.ordered_fill_probe"),
            H("A probe ordered by the coarse margin gaps attains the grid optimum"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "The natural margins L and U specify a fixed wall-free rectangle with whole source blocks. "
                    + "The set B contains the k bilateral axes. The nearest coarse distance is D, and A is "
                    + "the family of signs feasible at that distance. An enumeration e in Enum(B) is a bijection "
                    + "from the k ordered positions onto B. GapOrdered(e) means the absolute differences "
                    + "between the left and right margins are nondecreasing along e.")),
                Paragraph(Text(
                    "A probe t assigns an index from zero through the radius r to each bilateral axis. "
                    + "The score coordinate Y(t,i) equals r minus twice the index if the right margin is "
                    + "at least the left margin. Otherwise it equals twice the index minus r. "
                    + "In the normalized sign family, the positive sign selects the larger margin, "
                    + "with ties selecting the right margin. Ordered(t,e) means the score coordinates are nondecreasing "
                    + "along e. The minimum dot product against feasible signs is M(t), and the full parity-grid "
                    + "maximum of M is P(r). Fill means that there exists an admissible set of whole source "
                    + "blocks within the rectangle whose nearest coarse distance to the target is exactly D "
                    + "and which fills the target by tick n at width r plus one.")),
                Paragraph(Text(
                    "After orienting the coordinates, twice the selected total capacity is the sum of a "
                    + "constant and the sign dot product with the nonnegative margin gaps. The constant "
                    + "uses the sum of the margins on each bilateral axis and twice the available margin "
                    + "on each other axis. Reorienting the probes and signs together preserves their pairings.")),
                Paragraph(Text(
                    "Reflect a negative probe coordinate. If an adversarial sign has a negative entry "
                    + "there, replacing that entry by a positive one preserves feasibility and matches the "
                    + "reflected score. For the other sign the score increases. When two probe coordinates "
                    + "are out of order, exchanging them uses the same comparison. An adversarial sign "
                    + "that loses from the exchange can move its positive entry to the later axis, whose gap is at least as large, and stay "
                    + "feasible. Among score maximizers choose one maximizing the sum of coordinates with "
                    + "strictly increasing positive position weights. Any negative entry or inversion would "
                    + "raise that sum at the same optimal score. The resulting probe therefore suffices in "
                    + "the exact timing inequality at that radius. The conclusion allows tied gaps and "
                    + "applies with or without a complementary pair of feasible signs.")),
                Paragraph(Text(
                    "The parity-grid timing model is given in Geometric Intuition of Quantum Computing, "
                    + "section 38.48.2. "
                    + "https://github.com/the-omega-institute/trureturing-books/blob/"
                    + "64adbb6cf6bda61b2a77329a9a2a2730b46c6d2f/books/quantum-geometry/en/"
                    + "ch38-s48-fractal-isomorphic-hierarchy-and-1to2-spatiotemporal-renormalization.md"
                    + "#L60")),
                Paragraph(Text(
                    "Hastad, On the Size of Weights for Threshold Gates, section 1, defines signed weighted "
                    + "threshold inputs. Einy and Haimanko, Large Player Classes and Approximately Weighted Voting, "
                    + "section 2.1, Definition 1, define individual desirability by feasible replacements. "
                    + "https://www.csc.kth.se/~johanh/threshweights.pdf "
                    + "https://arxiv.org/abs/2610.08968v2"))),
            DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Statement()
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
        var margin = new Formula.Power(Naturals(), d);
        var score = Apply("M", t);
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, d, Sp, InMacro, Sp, Naturals(), Comma, Sp, Forall, Sp,
                l, Comma, Sp, u, Sp, InMacro, Sp, margin, Comma, Sp, Forall, Sp,
                distance, Comma, Sp, radius, Sp, InMacro, Sp, Naturals(), Comma),
            Seq(k, Sp, Le, Sp, distance, Sp, Land, Sp, Apply("Nonempty", a), Sp, Rightarrow,
                Sp, Forall, Sp, e, Sp, InMacro, Sp, Apply("Enum", b), Comma,
                Sp, Apply("GapOrdered", e), Sp, Rightarrow),
            Seq(Exists, Sp, t, Colon, Sp, b, Sp, To, Sp, Apply("Fin", width), Comma, Sp,
                Open, Forall, Sp, i, Sp, InMacro, Sp, b, Comma, Sp,
                D(0), Sp, Le, Sp, Apply("Y", t, i), Close, Sp, Land, Sp,
                Apply("Ordered", t, e), Sp, Land, Sp, score, Sp, Eq, Sp, Apply("P", radius)),
            Seq(Land, Sp, Open, Forall, Sp, n, Sp, InMacro, Sp, Naturals(), Comma, Sp,
                Apply("Fill", l, u, width, distance, n), Sp, Leftrightarrow, Sp,
                D(2), Open, width, Close, distance, Plus, score, Sp, Le, Sp,
                D(2), n, Plus, k, radius, Close)
        ]));
    }
}
