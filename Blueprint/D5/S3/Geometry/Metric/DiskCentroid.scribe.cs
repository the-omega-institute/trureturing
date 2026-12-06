using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Metric;

internal sealed class DiskCentroidDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp selected-chord bounds relative to the arithmetic centroid of a complex disk tuple.",
        H("Disk tuples, selected chords and the arithmetic centroid"),
        Blocks(
            Paragraph(Text(
                "Let I be any finite index type of cardinality n at least two. A complex tuple z may "
                + "have arbitrary repeated entries. Suppose every entry lies in the closed disk with "
                + "center c and real radius r, where r is nonnegative. Write b(i) for z(i) minus its "
                + "arithmetic mean, using Fintype.balance. Define L(x,y) as x times conjugate(y) minus "
                + "half the sum of their squared norms. The optimal coefficient C(n) is n squared "
                + "divided by 4(n-1) for n at most six, and 4(n-2) squared divided by n squared otherwise.")),
            Describe.Lean(
                DescribeId.Create("disk-centroid-bound"),
                DeclarationHandle.Create("D5/S3/Geometry/Metric/DiskCentroid.disk_centroid_bound"),
                H("The universal bound and its strict branch"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every selected pair, the squared norm of L(b(i),b(j)) is at most C(n) times "
                    + "r squared times the squared chord length. Equal indices and equal values are "
                    + "included, as is radius zero. If n is at least seven, r is positive and the "
                    + "selected values are distinct, this inequality is strict."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("disk-centroid-sharpness"),
                DeclarationHandle.Create("D5/S3/Geometry/Metric/DiskCentroid.disk_centroid_sharpness"),
                H("Attainment and sharpness in every dimension"),
                StatementSource.FromAuthor(Disp(Sharpness())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every integer n at least two, dimensions at most six admit a tuple in the "
                    + "unit disk and a distinct selected pair attaining C(n). In dimensions at least "
                    + "seven, every real B below C(n) is exceeded by the selected-pair quotient of "
                    + "some unit disk tuple. Together with the universal strict branch, this gives "
                    + "sharpness and nonattainment in every dimension at least seven."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "To prove the estimate, translate the disk to zero and rotate the selected chord to "
                + "the real axis. The arithmetic mean is transformed by the same affine map; no "
                + "translation invariance of L is assumed. Let a be the half chord length and y the "
                + "common perpendicular coordinate of its endpoints. Averaging their disk inequalities "
                + "gives a squared plus y squared at most r squared. The n-2 remaining perpendicular "
                + "coordinates sum to a number of absolute value at most (n-2)r. Consequently the "
                + "perpendicular coordinate Y after arithmetic centering satisfies absolute Y at most "
                + "k(r+absolute y), where k=(n-2)/n. Direct complex multiplication gives the squared "
                + "norm of L as the squared chord length times (a squared plus Y squared), including "
                + "when the chord vanishes. For a nonzero chord the quotient is therefore bounded by r squared minus "
                + "t squared plus k squared times (r+t) squared, with t=absolute y in [0,r].")),
            Paragraph(Text(
                "Completing the square bounds this polynomial by r squared divided by (1-k squared). "
                + "For n at most six its maximizing t is k squared times r divided by (1-k squared), "
                + "which is at most r, strictly below r when r is positive; at radius zero it equals r=0. "
                + "For n at least seven, k squared is greater than one half and the "
                + "polynomial increases up to t=r. A distinct chord forces t below r, giving strictness.")),
            Paragraph(Text(
                "The sharpness construction in the source uses unit disk entries a+it, -a+it, "
                + "and n-2 copies of -i, where a is the positive square root of 1-t squared and "
                + "0 is at most t below 1. Arithmetic centering leaves the selected chord unchanged. "
                + "Its quotient is exactly 1-t squared plus k squared times (1+t) squared. "
                + "For dimensions two through six, choosing t=k squared divided by (1-k squared) "
                + "gives equality. For dimensions at least seven, taking t toward 1 gives the "
                + "coefficient as a supremum; t=1 makes the selected endpoints collide. "
                + "The sharpness construction and optimization are geometric statements. The identity "
                + "between maximal variance and squared enclosing radius, and the normal single-jump "
                + "generator spectrum and escape-law identifications, are separate bridges.")),
            Paragraph(Text(
                "The estimate depends only on disk containment and arithmetic centering, and allows "
                + "every complex tuple of the given cardinality, with multiplicities retained. A motivating "
                + "family is equation (29) of Chruscinski et al., arXiv:2611.23556v1; Appendix B gives "
                + "the qutrit subfamily maximum 9/8. The present geometric statement makes no claim "
                + "about arbitrary nonnormal or multiple-jump generators, and no literature-wide "
                + "originality assertion. The upstream finite average and its real and imaginary "
                + "projections are reused directly from the pinned Mathlib interfaces."))),
        []));

    private static Formula V(string name) => F.Id(name);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(F.Forall, F.Sp, V(name), F.Colon, F.Sp, type, F.Comma, F.Sp, body);
    private static Formula App(string name, params Formula[] args) => Call(name, args);
    private static Formula Statement() =>
        All("I", V("FiniteType"), All("z", App("Function", V("I"), V("Complex")),
        All("c", V("Complex"), All("r", V("Real"),
        App("Implies", App("And", App("LE", Num(2), App("Card", V("I"))),
            App("And", App("LE", Num(0), V("r")),
                All("k", V("I"), App("LE", App("Norm", App("Sub", App("Apply", V("z"), V("k")),
                    V("c"))), V("r"))))),
        All("i", V("I"), All("j", V("I"),
            App("And", App("LE", Pair(), Bound()),
                App("Implies", App("And", App("LE", Num(7), App("Card", V("I"))),
                    App("And", App("LT", Num(0), V("r")),
                        App("NE", App("Apply", V("z"), V("i")), App("Apply", V("z"), V("j"))))),
                    App("LT", Pair(), Bound()))))))))));
    private static Formula Sharpness() =>
        All("n", V("Nat"), App("Implies", App("LE", Num(2), V("n")),
            App("And", App("Implies", App("LE", V("n"), Num(6)),
                DiskExists(App("Eq", WPair(), WBound(App("coefficient", V("n")))))),
                App("Implies", App("LE", Num(7), V("n")),
                    All("B", V("Real"), App("Implies", App("LT", V("B"), App("coefficient", V("n"))),
                        DiskExists(App("LT", WBound(V("B")), WPair()))))))));
    private static Formula DiskExists(Formula relation) =>
        App("Exists", V("w"), App("Function", App("Fin", V("n")), V("Complex")),
            App("And", All("k", App("Fin", V("n")),
                App("LE", App("Norm", App("Apply", V("w"), V("k"))), Num(1))),
                App("Exists", V("i"), App("Fin", V("n")),
                    App("Exists", V("j"), App("Fin", V("n")),
                        App("And", App("NE", App("Apply", V("w"), V("i")),
                            App("Apply", V("w"), V("j"))), relation)))));
    private static Formula WPair() => App("Pow", App("Norm", App("spectralPair",
        App("Apply", App("balance", V("w")), V("i")),
        App("Apply", App("balance", V("w")), V("j")))), Num(2));
    private static Formula WBound(Formula coefficient) => App("Mul", coefficient,
        App("Pow", App("Norm", App("Sub", App("Apply", V("w"), V("i")),
            App("Apply", V("w"), V("j")))), Num(2)));
    private static Formula Pair() => App("Pow", App("Norm", App("spectralPair",
        App("Apply", App("balance", V("z")), V("i")),
        App("Apply", App("balance", V("z")), V("j")))), Num(2));
    private static Formula Bound() => App("Mul", App("Mul", App("coefficient", App("Card", V("I"))),
        App("Pow", V("r"), Num(2))), App("Pow", App("Norm", App("Sub",
            App("Apply", V("z"), V("i")), App("Apply", V("z"), V("j")))), Num(2)));
}
