using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class FirstClippingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First contact and clipped volume for the Bell-diagonal CHSH score.",
        H("First CHSH clipping in the Bell tetrahedron"),
        Blocks(
            Paragraph(Text("Let T be the whole physical Bell-diagonal tetrahedron with volume 8/3. " +
                "For a real threshold b, let C_b be the solid where all three sums of two squared " +
                "correlations are at most b². For nonnegative b this is the sublevel of half the " +
                "optimized spin CHSH score. Write G(b) for one minus the normalized strict volume tail " +
                "and D(b) for the volume of C_b outside T divided by the volume of T. All volumes use " +
                "three-dimensional Lebesgue measure. " +
                "[Source statement and proof](https://github.com/the-omega-institute/trureturing/issues/43726#issuecomment-7654079055)")),
            Describe.Lean(
                DescribeId.Create("sharp-containment"),
                DeclarationHandle.Create(Owner + "cylinderSolid_subset_tetrahedron_iff"),
                H("Sharp containment threshold"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Le, F.Sp, F.Id("b"), F.Implies, F.Sp, F.Open,
                    F.Id("C"), F.Underscore, F.Grp(F.Id("b")), F.Subseteq, F.Sp, F.Id("T"), F.Iff, F.Sp,
                    F.Id("b"), F.Le, F.Sp, Contact(), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each signed pair sum is at most 2b/√2. Adding the three " +
                    "bounds for each face gives containment up to contact. The point with all " +
                    "three coordinates equal to b/√2 witnesses failure above contact. " +
                    "The solid depends on b² while the threshold uses b itself. In a symbolic " +
                    "example, b = −1 satisfies the signed bound and gives the same solid as b = 1, " +
                    "where containment fails."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cumulative-volume-balance"),
                DeclarationHandle.Create(Owner + "volumeCDF_eq_uncut_sub_loss"),
                H("Cumulative law and exterior loss"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Le, F.Sp, F.Id("b"), F.Implies, F.Sp, Call("G", "b"), F.Eq,
                    Uncut(), F.Minus, Call("D", "b")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The solid consists of a cube of half-side b/√2 and six " +
                    "disjoint protrusions. The protrusion with x > b/√2 has a transverse square " +
                    "of area 4(b²−x²). Integration gives uncut volume 8(2−√2)b³. Measurable " +
                    "complementation identifies G with the fraction of T inside the solid. " +
                    "The nonnegative threshold identifies the solid with the score sublevel " +
                    "and makes the signed cubic proportional to its volume. At a negative b " +
                    "the signed cubic minus the nonnegative loss is negative, while G is nonnegative " +
                    "(symbolic comparison)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cumulative-through-contact"),
                DeclarationHandle.Create(Owner + "volumeCDF_through_contact"),
                H("Cumulative law through first contact"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Le, F.Sp, F.Id("b"), F.Implies, F.Sp, F.Open,
                    Call("G", "b"), F.Eq, Uncut(), F.Iff, F.Sp,
                    F.Id("b"), F.Le, F.Sp, Contact(), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative b, the cubic is exact precisely through first contact, " +
                    "including the contact radius, because containment makes the exterior loss vanish. " +
                    "The signed cubic is negative for b < 0. At every radius above first contact, choose " +
                    "1/3 < r < b/√2. All cylinder inequalities are strict at (r,r,r), " +
                    "and its coordinate sum exceeds 1. A small open ball about that point lies " +
                    "outside T and inside the solid, so the loss is positive and G is strictly " +
                    "below the cubic (symbolic argument)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-exterior-loss"),
                DeclarationHandle.Create(Owner + "clippingLoss_exact"),
                H("Exact exterior loss through unit radius"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    Contact(), F.Le, F.Sp, F.Id("b"), F.Le, F.Sp, F.D(1), F.Implies, F.Sp,
                    Call("D", "b"), F.Eq,
                    F.D(9), F.Int, F.Underscore, F.Grp(F.Frac, F.Grp(F.D(1)), F.Grp(F.D(3))),
                    F.Caret, F.Grp(F.Id("c")), F.Sp,
                    F.Open, F.Id("x"), F.Minus, HalfThreshold(), F.Close, F.Caret, F.Grp(F.D(2)),
                    F.Thin, F.Id("dx"), F.Plus,
                    F.D(9), F.Int, F.Underscore, F.Grp(F.Id("c")), F.Caret, F.Grp(F.Id("u")), F.Sp,
                    F.Open, F.Id("s"), F.Underscore, F.Grp(F.Id("b")), F.Open, F.Id("x"), F.Close,
                    F.Minus, HalfThreshold(), F.Close, F.Caret, F.Grp(F.D(2)), F.Thin, F.Id("dx")))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Here c = b/√2, s_b(x) = √(b²−x²), and u = (1+2√(5b²−1))/5. " +
                        "Adding two distinct face inequalities shows that simultaneous strict " +
                        "violations require a coordinate of magnitude greater than 1. " +
                        "The four exterior caps are therefore pairwise disjoint on this interval.")),
                    Paragraph(Text("The part of a cap inside the cube has volume (3c−1)³/6. " +
                        "At contact all strict caps are empty and c = u = 1/3. Above contact each " +
                        "cap meets three positive protrusions after orienting its face normal " +
                        "to (1,1,1). For c < x < u the cut y+z > 1−x leaves a nondegenerate triangle " +
                        "of area 2(s_b(x)−(1−x)/2)². At x = u the strict section is empty because " +
                        "2s_b(u) = 1−u. The first normalized integral equals (3c−1)³/4.")),
                    Paragraph(Text("For the lower bound, take b = 1/√5 symbolically. Then " +
                        "u = 1/5 < c = 1/√10 < 1/3. Both integrals run backwards with squared " +
                        "integrands, and the first is strictly negative. Their sum is negative " +
                        "while the loss vanishes by containment.")),
                    Paragraph(Text("Above b = 1, a neighborhood of (r,0,0) with 1 < r < b " +
                        "lies in two caps, and the transverse cut level 1−x is negative for x > 1. " +
                        "For 1 < b ≤ √2, a symbolic comparison also rules out extending the formula. " +
                        "In each positive protrusion the extrapolated triangle area exceeds the true " +
                        "area by (x−1)² on (1,u], and the extrapolation omits the full square on (u,b]. " +
                        "With e = u−1, the excess integrates to e³/3 and the omitted area integrates " +
                        "to at most e²(b−u) = e⁴/[4(b+u)] < e³/3. The extrapolated formula thus exceeds " +
                        "even the sum of the four normalized cap volumes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("right-cubic-loss"),
                DeclarationHandle.Create(Owner + "clippingLoss_cubic_limit"),
                H("Cubic right-hand loss"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("b"), F.To, F.Sp, F.Open, Contact(), F.Close, F.Caret, F.Grp(F.Plus),
                    F.Implies, F.Sp, Call("D", "b"), F.Slash, F.DeltaLower, F.Caret, F.Grp(F.D(3)),
                    F.To, F.Sp, F.D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write δ = 3b/√2−1. Near contact the square-root section " +
                    "is bounded by affine sections with support lengths δ−16δ² and δ. Their " +
                    "normalized integrals bound the protrusion contribution between " +
                    "3(δ−16δ²)³/4 and 3δ³/4. The cube contribution is δ³/4. " +
                    "The right-hand filter is essential. Immediately to the left, containment " +
                    "gives D(b) = 0 and the quotient is zero (symbolic consequence)."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, string arg) => F.Seq(F.Id(name), F.Open, F.Id(arg), F.Close);

    private static Formula Contact() => F.Seq(F.Frac, F.Grp(F.Sqrt, F.Grp(F.D(2))), F.Grp(F.D(3)));

    private static Formula Uncut() => F.Seq(F.D(3), F.Open, F.D(2), F.Minus, F.Sqrt, F.Grp(F.D(2)),
        F.Close, F.Id("b"), F.Caret, F.Grp(F.D(3)));

    private static Formula HalfThreshold() =>
        F.Seq(F.Frac, F.Grp(F.D(1), F.Minus, F.Id("x")), F.Grp(F.D(2)));
}
