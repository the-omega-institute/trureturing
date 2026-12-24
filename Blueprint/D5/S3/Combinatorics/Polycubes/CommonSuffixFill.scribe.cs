using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class CommonSuffixFillDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polycubes/CommonSuffixFill.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common feasible suffix-minimum vector gives an exact ordered probe with at most one jump.",
        H("Common Suffix Minima for Rectangular Fill"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("common-suffix-fill"),
                DeclarationHandle.Create(Module + "common_suffix_fill"),
                H("Greedy tests and the attained optimum"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix natural left and right margins in the wall-free rectangular whole-source "
                        + "model. The sign family at nearest distance D is nonempty. D is at least "
                        + "the number K of bilateral axes, and the input bijection e : Fin K ≃ Axis "
                        + "lists those axes in nondecreasing absolute margin-gap order. A separate "
                        + "bijection beta : Σ j : Fin n, Fin (m j) ≃ Fin K groups the same ordered "
                        + "axes into nonempty equal-gap classes, with strictly increasing gaps g and "
                        + "marginGap(e(beta(j,i))) = g(j). The construction keeps the given order within "
                        + "each class. The baseline C sums both margins on bilateral axes and twice "
                        + "the larger margin on the other axes. Set H = 2D − C and "
                        + "T = max(0, ceil((H + sum_j g(j)m(j))/2)).")),
                    Paragraph(Text(
                        "Feasible(p) says that each positive count is at most its class size and "
                        + "the weighted sum of the positive counts reaches T. A positive sign selects "
                        + "the larger margin, taking the right orientation on a tie. Let u(j) be the attained "
                        + "minimum of the positive suffix count from j onward. Minima(u) states both "
                        + "attainment and the lower bound for every j from zero through n. Top(j,c) "
                        + "takes all earlier axes and min(c, suffix-size) of the heaviest suffix axes, "
                        + "then tests the same capacity condition. The candidate p star has entries "
                        + "u(j) minus u(j+1). Fits(p star) gives its class size bounds. Common is "
                        + "the existence of a feasible vector that attains all the u values, and the "
                        + "one-boundary conclusion is conditional on Feasible(p star).")),
                    Paragraph(Text(
                        "Put S(j) equal to twice u(j) minus the number of axes in its suffix. "
                        + "Largest(a) means that a is a boundary from zero through n maximizing S. "
                        + "The same boundary works for every natural radius r. Let b be the parity "
                        + "remainder of r modulo two. The value V(r,a) is b times S(0) plus "
                        + "(r minus b) times S(a). The score P(r) maximizes the minimum sign dot "
                        + "product over all fine probes, taking the minimum over feasible signs. "
                        + "Attains(r,a,V) means that an actual fine probe attains V with aligned "
                        + "coordinates b in the classes before a and r in the others. If R is at "
                        + "least L, an aligned coordinate y gives fine index (r−y)/2. Otherwise "
                        + "the index is (r+y)/2. Fill(r,t) means that a whole-source family "
                        + "with the prescribed margins and exact nearest distance D fills the "
                        + "target of width r+1 by the natural tick t.")),
                    Paragraph(Text(
                        "Each independent suffix minimum can be found by the heaviest-axis test. "
                        + "Among count vectors satisfying the class bounds and the cap of c axes on "
                        + "the given suffix, filling the prefix and taking the min(c, suffix-size) heaviest suffix axes "
                        + "maximizes the weight by cumulative-count comparison. In comparing adjacent "
                        + "minima, an attaining vector at either cut bounds the change by the size "
                        + "of the intervening class. Taking differences therefore gives the only "
                        + "possible common vector. It is a witness exactly when its capacity suffices.")),
                    Paragraph(Text(
                        "For a common vector, put its positive signs at the lowest indices in "
                        + "each class. Each within-class suffix count is the maximum of the next "
                        + "boundary count and the current boundary count less the omitted prefix "
                        + "length. Thus this single feasible sign minimizes every individual-axis "
                        + "suffix count. Summation by parts gives the worst score against any "
                        + "nonnegative ordered probe. The net signed sum reaches a suffix maximum "
                        + "at some class boundary, since within a class the signs are positive "
                        + "before they are negative. A single jump at a maximizing boundary attains "
                        + "the optimal parity-grid score and yields the exact timing inequality.")),
                    Paragraph(Text(
                        "The greedy test is exact for the existence of a common vector. A failed "
                        + "test leaves the general outer maximum to be determined by other bounds. "
                        + "The prefix-count order of complete simple games is related by reversing the "
                        + "class order [Kurz and Tautenhahn, Section 2](https://arxiv.org/html/1001.3045#S2). "
                        + "The fill formula uses the additional parity-grid and original timing correspondence."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Statement()
    {
        var u = F.Id("u");
        var j = F.Id("j");
        var c = F.Id("c");
        var a = F.Id("a");
        var r = F.Id("r");
        var t = F.Id("t");
        var n = F.Id("n");
        var d = F.Id("D");
        var k = F.Id("K");
        var p = F.Id("pstar");
        var beta = F.Id("beta");
        var value = Apply("V", r, a);
        return Disp(new Formula.Aligned([
            Seq(Exists, Sp, n, Comma, Sp, F.Id("m"), Comma, Sp, F.Id("g"), Comma, Sp,
                beta, Comma, Sp, u, Comma, Sp,
                Apply("Classes", n, F.Id("m"), F.Id("g"), F.Id("e"), beta),
                Sp, Land, Sp, Apply("Minima", u)),
            Seq(Land, Sp, Open, Forall, Sp, j, Sp, Le, Sp, n, Comma, Sp, Forall, Sp, c, Comma, Sp,
                Apply("u", j), Sp, Le, Sp, c, Sp, Leftrightarrow, Sp,
                Apply("Feasible", Apply("Top", j, c)), Close),
            Seq(Land, Sp, Apply("Fits", p), Sp, Land, Sp, Open, Apply("Common", u), Sp,
                Leftrightarrow, Sp, Apply("Feasible", p), Close),
            Seq(Land, Sp, Open, Apply("Feasible", p), Sp, Rightarrow, Sp,
                Exists, Sp, a, Sp, Le, Sp, n, Comma, Sp, Apply("Largest", a), Sp,
                Land, Sp, Open, Forall, Sp, r, Comma, Sp, Apply("P", r), Sp, Eq, Sp, value,
                Sp, Land, Sp, Apply("Attains", r, a, value)),
            Seq(Sp, Land, Sp, Open, Forall, Sp, t, Comma, Sp, Apply("Fill", r, t), Sp,
                Leftrightarrow, Sp, D(2), Open, r, Plus, D(1), Close, d, Plus, value, Sp, Le, Sp,
                D(2), t, Plus, k, r, Close, Close, Close)
        ]));
    }
}
