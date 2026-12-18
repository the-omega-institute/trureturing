using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorLargeFactorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorLargeFactor.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Let lam be a real number, sigma a ring hom from Q(lam) to C, g the generator of Q(lam), y = sigma(g) and c = 3011/96 + 581 sqrt(249)/288, about 63.198. If y is not real when Re y > 0 and c <= |y^2 (1 - y^2)|^2, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; with N = |y|^2 and W = (N + 1)^2 - 4 (Re y)^2, |y^2 (1 - y^2)|^2 = N^2 W, and N^2 W >= c puts (Re y, |y|) in the inequalities of the right half-plane criterion or those of the left half-plane criterion in radius form, because c is the maximum of N^2 (4 - N)(3N - 2); c is also the supremum of N^2 W over the non-real y covered by neither criterion (hand derivation).",
        H("One conjugate with a large factor"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2) and t <= 2 to 2 / t - 1. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k; these starts reach 1 or 2 for every multiplier. " +
                "For a ring hom sigma from Q(lam) to C write y = sigma(lam), the image of the generator; for algebraic lam it is a conjugate of lam. " +
                "Two frozen criteria say that only the trivial list reaches 1 or 2 when y lies in a region: " +
                "Re y > 0, y not real and |y|^2 - Re y >= 3/2 (mirrorStep_hits_iff_of_right of MirrorConeCriterion); " +
                "Re y <= 0 and 1 + 2|y| < 2|y|^3 (mirrorStep_hits_iff_of_left of MirrorCubicIntegers, the radius form of the left half-plane classification).")),
            Paragraph(Text(
                "The question. The criteria above need the position of y in one of two regions. " +
                "This module replaces the two regions by one quantity, the factor |y^2 (1 - y^2)|^2, the squared absolute value of the image of x = g^2 (1 - g^2) under sigma, with no bound on the degree of lam and without integrality. " +
                "When this factor is at least c, y lies in one of the two half-plane regions.")),
            Paragraph(Text(
                "Literature. The statement is derived in this repository. Bounding the position of conjugates through the product formula for the norm, as in the corollary below, is a routine method of algebraic number theory. " +
                "The search covered the mirror-line modules of this repository and their registered layers, and the pinned Mathlib, which supplies the product formula NumberField.InfinitePlace.prod_eq_abs_norm used for the corollary. " +
                "No source stating this result was found; not finding a source does not show that none exists. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-large-factor-main"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_large_factor"),
                H("Large-factor theorem"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real, sigma any ring hom from Q(lam) to C, g the generator of Q(lam), y = sigma(g) and c = 3011/96 + 581 sqrt(249)/288. " +
                        "Suppose that y is not real when Re y > 0 (hne) and c <= |sigma(g^2 (1 - g^2))|^2 = |y^2 (1 - y^2)|^2 (hbig). " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "lam may be transcendental; sigma may then send g to any transcendental complex number.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Write y = a + b i, N = |y|^2 and W = |1 - y|^2 |1 + y|^2 = (N + 1)^2 - 4 a^2, so |y^2 (1 - y^2)|^2 = N^2 W. " +
                        "Step 1. Write p(N) = N^2 (4 - N)(3N - 2), s = sqrt(249) and N* = (21 + s)/12. Then c = p(N*) and c - p(N) = (N - N*)^2 (3 (N - N')^2 + kappa) with N' = (7 - s)/12 and kappa = 17/8 + 7 s/24 - 3 N'^2 > 0, so p(N) <= c for every real N; this identity is the certificate used in the compiled proof. " +
                        "Step 2, a <= 0. W <= (N + 1)^2, so (N (N + 1))^2 >= c > 31, N (N + 1) > 5.5, N > 1.89, |y| > 1.37, and 2|y|^3 = 2|y| N > 3.78|y| > 1 + 2|y|: this is the hypothesis of mirrorStep_hits_iff_of_left, which does not ask y to be non-real. " +
                        "Step 3, a > 0. Suppose N - a < 3/2. For N <= 3/2, N^2 W <= N^2 (N + 1)^2 <= (15/4)^2 = 225/16 < 31 < c. For N > 3/2, a > N - 3/2 > 0 gives W < (N + 1)^2 - (2N - 3)^2 = (4 - N)(3N - 2), so N^2 W < p(N) <= c. " +
                        "Both contradict N^2 W >= c, so N - a >= 3/2; with b != 0 from hne this is the hypothesis of mirrorStep_hits_iff_of_right.")),
                    Paragraph(Text(
                        "Earlier theorems used: mirrorStep_hits_iff_of_right of MirrorConeCriterion for the right half-plane; mirrorStep_hits_iff_of_left of MirrorCubicIntegers for the left half-plane. " +
                        "The degree-3 classification of MirrorCubicIntegers and mirrorStep_hits_iff of MirrorLineAddress are not used.")),
                    Paragraph(Text(
                        "Range of the argument. The constant c is exact for this argument: on the set of non-real y covered by neither half-plane criterion the supremum of N^2 W is c, and it is not attained, so hbig is written with <=. " +
                        "The points with N = N* (about 3.06498) and Re y decreasing to N* - 3/2 (about 1.56498), where (Im y)^2 tends to about 0.61582, are covered by neither criterion and have N^2 W tending to c (hand derivation; c is about 63.19800472, high-precision floating point). " +
                        "For Re y <= 0 the values of N^2 W on the set not covered by the left half-plane criterion are at most (n0^2 (n0^2 + 1))^2, about 11.80, with n0 the real root of 2 n^3 - 2 n - 1 (hand derivation; floating point); a separate threshold for that half-plane is not stated, because there the left half-plane criterion has the weaker hypothesis.")),
                    Paragraph(Text(
                        "Necessity of hne. For lam = 3 let sigma be the embedding of Q(3) into C through R, so y = 3 is real with Re y > 0. " +
                        "Then |y^2 (1 - y^2)|^2 = |9 (1 - 9)|^2 = 5184 >= c, the start 7/3 goes to 3 (7/3 - 2) = 1 in one step, and 7/3 is not on the trivial list, since 4 (-2)^k (4/3) = 13/3 has no solution; this example is compiled in the registration of this theorem. " +
                        "A second example: let lam, about 2.8312, be the real root of X^3 - 2 X^2 - 2 X - 1, irreducible with discriminant -83, and sigma the identity embedding; then |x|^2 is about 3162 >= c and 3 -> lam -> lam (lam - 2) -> lam^3 - 2 lam^2 - 2 lam = 1 reaches 1 in three steps while 3 is not on the trivial list (hand derivation, not compiled; irreducibility and discriminant exact computation, the factor floating point). " +
                        "hne asks y to be non-real only when Re y > 0, because the left half-plane criterion does not need it; a real y with Re y <= 0 that satisfies hbig has y < -1.8 (hand derivation).")),
                    Paragraph(Text(
                        "Necessity of hbig. The two non-real conjugates of the real root of X^3 - 2 X^2 - 2 X - 1 have real part about -0.4156, so they satisfy hne; with sigma either of their embeddings every hypothesis except hbig holds (their factor is about 0.142), while 3 -> lam -> lam (lam - 2) -> 1 reaches 1 and 3 is not on the trivial list. So the statement without hbig is false (hand derivation, not compiled; the readings are floating point).")),
                    Paragraph(Text(
                        "Corollary by the norm and the real places (a consequence, not a declaration of this module). Let lam be real, n the degree of lam over Q, r1 the number of real places of K = Q(lam), x = g^2 (1 - g^2), P the product of w(x) over the real places w and N(x) the norm of x from K to Q. " +
                        "If r1 < n and c^(n - r1) P^2 <= N(x)^2, then lam is algebraic, n - r1 = 2 r2 with r2 >= 1 complex places, x != 0, and the product formula |N(x)| = P Q, with Q the product of w(x)^2 over the complex places (NumberField.InfinitePlace.prod_eq_abs_norm), turns the hypothesis into c^r2 <= Q; by pigeonhole some complex place w has w(x)^2 >= c. " +
                        "The embedding of that place sends g to a non-real number and w(x) = |sigma_w(x)|, so the theorem applies to it. " +
                        "This derivation of the corollary from the theorem of this module is a hand derivation; it is not compiled in this repository and is not part of this module.")),
                    Paragraph(Text(
                        "Special cases of the corollary. On the interval [-rho, rho] with rho^2 = (1 + sqrt 2)/2 (rho about 1.0987), |r^2 (1 - r^2)| <= 1/4, so for an algebraic integer with a non-real conjugate, x != 0 and all real conjugates in [-rho, rho], c^r2 <= 4^r1 suffices (hand derivation). " +
                        "For a root lam of X^4 - 3 X^3 + 2 X^2 + 3 X - 2, irreducible over Q (exact computation), r1 = 2, r2 = 1 and N(x) = 4 (exact computation); the real-place product P is about 0.02955 and c P is about 1.868 <= 4 (high-precision floating point), so the corollary applies.")),
                    Paragraph(Text(
                        "The theorem is strictly stronger than the corollary. Let lam, about 1.99917, be the real root of 100 X^5 - 500 X^4 + 1101 X^3 - 1005 X^2 + 11 X - 9, irreducible over Q with one real root. " +
                        "Its non-real conjugate y, about 1.49987 + 1.65799 i, has factor |y^2 (1 - y^2)|^2 about 674.2 >= c, so hne and hbig hold for its embedding; the other pair has factor about 8.3 * 10^-5. " +
                        "N(x) = -16670853/25000000 and the real-place factor is about 11.977, so c^4 P^2 is about 2.29 * 10^9 while N(x)^2 is about 0.445, and the hypothesis of the corollary fails " +
                        "(irreducibility and N(x) exact computation, the other readings 50-digit floating point)."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the main theorem carries the core inequality with the exact maximum of N^2 (4 - N)(3N - 2) and the formula for |y^2 (1 - y^2)|^2, and then applies the frozen half-plane criteria; " +
                "its private helpers (the bound N^2 (4 - N)(3N - 2) <= c, the core inequality, and the formula for |y^2 (1 - y^2)|^2) are consumed by it.")))));
}
