using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class OctahedronDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The CHSH score distribution on the separable Bell octahedron.",
        H("The CHSH law on the separable Bell octahedron"),
        Blocks(
            Paragraph(Text("Write O for the Bell-diagonal correlations with |x|+|y|+|z| ≤ 1. " +
                "Draw correlations uniformly in product Lebesgue volume, and let X be the square root " +
                "of the largest pair-square sum, or half the optimized spin CHSH score. Let " +
                "G(b) be the probability of X ≤ b. For b ≥ 0 the sublevel is the part of the " +
                "pairwise cylinder solid C_b in O. [Source derivation](" +
                "https://github.com/the-omega-institute/trureturing/issues/43762#issuecomment-7657383943)")),
            Describe.Lean(
                DescribeId.Create("octahedron-volume"),
                DeclarationHandle.Create(Owner + "volume_octahedron"),
                H("Volume normalization"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("Vol"), F.Open, F.Id("O"), F.Close, F.Eq,
                    F.Frac, F.Grp(F.D(4)), F.Grp(F.D(3))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At fixed x in [−1,1] the transverse diamond has area " +
                    "2(1−|x|)². The two halves each integrate to 2/3, and the central " +
                    "section has zero three-dimensional volume."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("outside-thresholds"),
                DeclarationHandle.Create(Owner + "octahedronCDF_outside"),
                H("Sharp support endpoints"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Open, Call("G"), F.Eq, F.D(0), F.Iff, F.Sp, F.Id("b"), F.Le, F.D(0), F.Close,
                    F.Sp, F.Land, F.Sp,
                    F.Open, Call("G"), F.Eq, F.D(1), F.Iff, F.D(1), F.Le, F.Sp, F.Id("b"), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The square root is nonnegative, and its zero sublevel " +
                    "is a singleton of zero volume. For b > 0, the sublevel contains a small open " +
                    "neighborhood of the origin. Each pair norm is bounded by the sum of the three " +
                    "magnitudes, so the whole octahedron is included at unit radius. For b < 1, " +
                    "the interior axial point ((max(b,0)+1)/2,0,0) has score greater than b. " +
                    "Continuity puts a small open neighborhood of that point in the strict tail. " +
                    "Both neighborhoods have positive product volume."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("adjacent-overlap"),
                DeclarationHandle.Create(Owner + "adjacentVolume_exact"),
                H("Adjacent cap intersection"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Open, F.D(0), F.Lt, Call("B"), F.Iff, Contact(), F.Lt, AbsB(), F.Close,
                    F.Land, F.Sp, F.Open, Call("B"), F.Eq, F.D(0), F.Iff, AbsB(), F.Le, Contact(), F.Close,
                    F.Land, F.Sp, F.Open,
                    F.D(0), F.Le, F.Sp, F.Id("b"), F.Le, F.D(1), F.Implies, F.Sp,
                    F.Open,
                    F.Open, F.Id("b"), F.Le, Contact(), F.Implies, F.Sp, Call("B"), F.Eq, F.D(0), F.Close,
                    F.Land, F.Sp, F.Open, Contact(), F.Lt, F.Id("b"), F.Implies, F.Sp, Call("B"), F.Eq,
                    F.D(4), F.Int, F.Underscore, F.Grp(Contact()), F.Caret, F.Grp(F.Id("b")),
                    F.Open, F.Sqrt, F.Grp(F.D(2)), F.Id("u"), F.Minus, F.D(1), F.Close,
                    F.Sqrt, F.Grp(Square("b"), F.Minus, Square("u")), F.Thin, F.Id("du"),
                    F.Close, F.Close, F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write β = 1/√2. The raw volume B(b) measures the part of C_b " +
                        "where x+y > 1+|z|. For b in [0,1], the coordinates u=(x+y)/√2 and " +
                        "v=(x−y)/√2 give rectangular sections for β < u ≤ b, with sides " +
                        "2√(b²−u²) and 2(√2u−1). The bound b ≤ 1 gives x,y ≤ 1 from the " +
                        "xy-cylinder bound. The face inequality then gives |z| < min(x,y), " +
                        "which ensures the two remaining cylinder inequalities.")),
                    Paragraph(Text("At b ≤ β in the physical interval the strict overlap is empty. " +
                        "For β < b ≤ 1, the displayed integrand is continuous and nonnegative on " +
                        "[β,b] and positive at u=(β+b)/2, so its integral is positive. " +
                        "The solid depends on b², so B is even and the classification uses |b|. " +
                        "For |b| > 1, the overlap contains the positive-volume unit-radius overlap " +
                        "and is bounded by the cylinder solid of radius |b|, which has finite volume. " +
                        "Extending the displayed zero " +
                        "branch to b = −1 would give zero where B(−1) = B(1) > 0. " +
                        "Above unit radius the projected chart can overcount. At b = 5/4, " +
                        "the point (6/5,17/50,1/2) satisfies the face and xy-cylinder " +
                        "inequalities strictly and violates the xz-cylinder bound. A neighborhood " +
                        "of this point contributes positive volume to the chart."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octahedron-cdf"),
                DeclarationHandle.Create(Owner + "octahedronCDF_balance"),
                H("Exact cumulative law"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Le, F.Sp, F.Id("b"), F.Le, F.D(1), F.Implies, F.Sp, Call("G"), F.Eq,
                    F.D(6), F.Open, F.D(2), F.Minus, F.Sqrt, F.Grp(F.D(2)), F.Close,
                    F.Id("b"), F.Caret, F.Grp(F.D(3)), F.Minus, F.D(4),
                    F.Id("D"), F.Underscore, F.Grp(F.Id("T")), F.Open, F.Id("b"), F.Close,
                    F.Plus, F.D(9), Call("B")))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The physical tetrahedron T and its central reflection −T " +
                        "intersect in O. For b in [0,1], the strict caps within each parity are " +
                        "disjoint, so a point lies in at most two caps. Opposite faces have " +
                        "disjoint caps. Each cap has three adjacent partners of the opposite " +
                        "parity, giving twelve unordered pairs. Their strict intersections are " +
                        "empty through β and have positive volume for β < b ≤ 1. Coordinate " +
                        "permutations and signed flips give each pair the volume B(b).")),
                    Paragraph(Text("The cylinder volume is 8(2−√2)b³. Each tetrahedral exterior " +
                        "has volume (8/3)D_T(b), where D_T is clippingLoss. Inclusion–exclusion " +
                        "adds back 12B(b). Dividing by 4/3 yields the multipliers 6, −4 and 9.")),
                    Paragraph(Text("The signed cubic term uses b ≥ 0. The solid has radius |b|, " +
                        "while the physical CDF is zero for negative b. For example, at b = −1/4 " +
                        "both corrections vanish by symmetry and the cubic is strictly negative. " +
                        "The upper bound b ≤ 1 ensures disjointness within each parity. At b = 5/4, " +
                        "a neighborhood of (9/8,0,0) belongs to two strict caps of each parity. " +
                        "Summing adjacent pairs counts four intersections there, where the " +
                        "common exterior should contribute once.")),
                    Paragraph(Text("The frozen tetrahedral balance and contact theorem give " +
                        "D_T(b)=0 through √2/3. The frozen clippingLoss_exact gives D_T on " +
                        "[√2/3,1]. Together with the adjacent overlap and outside thresholds, " +
                        "these formulas give G on the whole real line. " +
                        "[First tetrahedral clipping](FirstClipping.md)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("left-cubic-tail"),
                DeclarationHandle.Create(Owner + "octahedronCDF_cubic_limit"),
                H("Sharp left-hand cubic tail"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("b"), F.To, F.D(1), F.Caret, F.Grp(F.Minus), F.Implies, F.Sp,
                    F.Frac, F.Grp(F.D(1), F.Minus, Call("G")),
                    F.Grp(F.Open, F.D(1), F.Minus, F.Id("b"), F.Close, F.Caret, F.Grp(F.D(3))),
                    F.To, F.D(3)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 1/2 ≤ s ≤ 1 the six signed axial caps above magnitude s " +
                    "are disjoint. Integrating the transverse diamonds gives their total " +
                    "probability 3(1−s)³. Near b=1, an axial magnitude above b implies X>b. " +
                    "Conversely, X>b forces a magnitude above b−4(1−b)². Putting ε=1−b, " +
                    "the normalized tail quotient lies between 3 and 3(1+4ε)³. " +
                    "Both bounds tend to 3 as b approaches 1 from below. For b > 1, the CDF has already " +
                    "saturated at 1, so the quotient is zero on approach from above."))),
                DescribeRole.Theorem))));

    private static Formula Contact() => F.Seq(
        F.Frac, F.Grp(F.D(1)), F.Grp(F.Sqrt, F.Grp(F.D(2))));

    private static Formula Square(string name) => F.Seq(F.Id(name), F.Caret, F.Grp(F.D(2)));

    private static Formula AbsB() => F.Seq(F.Lvert, F.Sp, F.Id("b"), F.Rvert);

    private static Formula Call(string name) => F.Seq(F.Id(name), F.Open, F.Id("b"), F.Close);
}
