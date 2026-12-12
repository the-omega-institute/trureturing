using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds;

internal sealed class AnisotropicCHSHArcCountDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef LiangHarriganBartlettRudolph =
        LibraryNoteRef.Create("D5/L/BellInequalities/liangharriganbartlettrudolph2010random");
    private static readonly LibraryNoteRef HallCheng =
        LibraryNoteRef.Create("D5/L/BellInequalities/hallcheng2022horodecki");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The distribution of the number of nonempty strict Bob violation arcs for uniform Alice orientation.",
        H("Planar CHSH arc counts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anisotropic-chsh-arc-count-law"),
                DeclarationHandle.Create("D5/S3/QuantumBounds/AnisotropicCHSHArcCount.arc_count_law"),
                H("Arc count probabilities over a projective period"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(LiangHarriganBartlettRudolph, HallCheng),
                Blocks(
                    Paragraph(Text(
                        "Take real openings α and β and a diagonal tensor diag(a,b) with 0 ≤ b ≤ a ≤ 1. "
                        + "Alice's transformed directions p and q use angles γ and γ + α, and Bob's "
                        + "directions use θ and θ + β. For each real γ, the rotation law gives the strict "
                        + "Bob violation set E as the disjoint union of the ordered arcs C and D. The two "
                        + "squared half-amplitudes U and V come from the ordered pairs (p,q) and (q,p). "
                        + "The count N is the sum of the indicators of the two nonempty arcs. Threshold "
                        + "equality contributes zero to its corresponding indicator.")),
                    Paragraph(Text(
                        "The bound a ≤ 1 makes both transformed directions have squared length at most "
                        + "one under 0 ≤ b ≤ a, as required by the Bob rotation law and its disjointness "
                        + "clause. In a symbolic example, take a = b = 2 and α = β = 0. Then p = q "
                        + "and both ordered squared half-amplitudes equal 4, so the two arcs coincide "
                        + "and are nonempty.")),
                    Paragraph(Text(
                        "Set x = 2γ + α, A = cos α, B = sin α cos β, "
                        + "m = (a² + b²)/2 + ab |sin α sin β|, d = (a² − b²)/2, "
                        + "and R = d √(A² + B²). The two harmonics have center separation 2δ in the "
                        + "doubled coordinate, where δ = arccos((A² − B²)/(A² + B²))/2 when R > 0. "
                        + "Let h = arccos((1 − m)/R), with arccos taking value zero above one and π below "
                        + "minus one. Each strict threshold has marginal mass h/π. Their intersection wraps "
                        + "around the circle in up to two pieces whose combined normalized mass is "
                        + "j = ((h − δ)₊ + (h − (π − δ))₊)/π, with z₊ = max(z,0). "
                        + "Open and closed arcs at these widths agree for purposes of measure. The count "
                        + "maintains the strict threshold at every orientation.")),
                    Paragraph(Text(
                        "The sign condition 0 ≤ b, together with b ≤ a, permits ab to serve as the "
                        + "magnitude factor |ab| in the determinant term of m. In a symbolic example "
                        + "with a = 1, b = −1 and α = β = π/2, that contribution is 1, while using ab "
                        + "gives −1. The ordering b ≤ a gives d ≥ 0 in the nonnegative range, so the "
                        + "chosen radius R = d √(A² + B²) is nonnegative. Reversing the order when "
                        + "A² + B² > 0 would make this expression negative.")),
                    Paragraph(Text(
                        "The frequencies P₀, P₁ and P₂ divide the Lebesgue masses on (t,t + π] by π. "
                        + "Every real t yields the same tuple. For R = 0 the tuple is (0,0,1) if m > 1 "
                        + "and (1,0,0) if m ≤ 1.")),
                    Paragraph(Text(
                        "The Bob arc decomposition uses the sign-pattern exclusivity of Liang et al., "
                        + "Eq. (6) and Supplementary Materials §I.2, Eq. (23), of arXiv:0909.0990v3. "
                        + "Hall and Cheng, Theorem 1 in §3.2 and Appendix A of arXiv:2109.09890v3, "
                        + "give the attained optimized fixed-opening peak for unbiased observables. "
                        + "Here the statistic is the count of Bob arcs across Alice orientations."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula c = F.Id("C");
        Formula d = F.Id("D");
        Formula u = F.Id("U");
        Formula v = F.Id("V");
        Formula h = F.Id("h");
        Formula j = F.Id("j");
        return Disp(new Formula.Aligned([
            Seq(D(0), Sp, Le, Sp, F.Id("b"), Sp, Le, Sp, F.Id("a"), Sp, Le, Sp, D(1)),
            Seq(u, Sp, Eq, Sp, Harmonic(Plus), Comma, Sp, Quad, Sp, v, Sp, Eq, Sp, Harmonic(Minus)),
            Seq(F.Id("E"), Sp, Eq, Sp, c, Sp, Cup, Sp, d, Comma, Sp, Quad, Sp, Call("Disjoint", c, d)),
            Seq(c, Sp, Neq, Sp, Emptyset, Sp, Iff, Sp, D(1), Sp, Lt, Sp, u, Comma, Sp, Quad, Sp,
                d, Sp, Neq, Sp, Emptyset, Sp, Iff, Sp, D(1), Sp, Lt, Sp, v),
            Seq(Call("N", GammaLower), Sp, Eq, Sp, Call("indicator", Seq(D(1), Sp, Lt, Sp, u)),
                Plus, Call("indicator", Seq(D(1), Sp, Lt, Sp, v))),
            Seq(F.Id("R"), Sp, Gt, Sp, D(0), Sp, Quad, Sp, Tuple(IndexedP(0), IndexedP(1), IndexedP(2)), Sp, Eq, Sp,
                Tuple(Seq(D(1), Minus, new Formula.Fraction(Seq(D(2), h), Pi), Plus, j),
                    Seq(new Formula.Fraction(Seq(D(2), h), Pi), Minus, D(2), j), j)),
            Seq(F.Id("R"), Sp, Eq, Sp, D(0), Comma, Sp, Quad, Sp, F.Id("m"), Sp, Gt, Sp, D(1), Sp, Quad, Sp,
                Tuple(IndexedP(0), IndexedP(1), IndexedP(2)), Sp, Eq, Sp, Tuple(D(0), D(0), D(1))),
            Seq(F.Id("R"), Sp, Eq, Sp, D(0), Comma, Sp, Quad, Sp, F.Id("m"), Sp, Le, Sp, D(1), Sp, Quad, Sp,
                Tuple(IndexedP(0), IndexedP(1), IndexedP(2)), Sp, Eq, Sp, Tuple(D(1), D(0), D(0)))
        ]));
    }

    private static Formula Harmonic(Formula sign) =>
        Seq(F.Id("m"), Plus, F.Id("d"), Open, F.Id("A"), Call("cos", F.Id("x")),
            sign, F.Id("B"), Call("sin", F.Id("x")), Close);

    private static Formula IndexedP(byte k) => new Formula.Subscript(F.Id("P"), D(k));

    private static Formula Tuple(Formula x, Formula y, Formula z) =>
        Seq(Open, x, Comma, y, Comma, z, Close);
}
