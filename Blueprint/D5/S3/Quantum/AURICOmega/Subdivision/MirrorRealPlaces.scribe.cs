using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorRealPlacesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorRealPlaces.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Let lam be a real number of degree n over Q, R the number of ring homs Q(lam) -> R, g the generator of Q(lam), x = g^2 (1 - g^2) and c = 3011/96 + 581 sqrt(249)/288, about 63.198. If R < n and c^(n - R) P^2 <= N(x)^2, with P the product of the values of x under the ring homs to R and N the norm to Q, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; R < n makes lam algebraic with R = r1 real places and n - R = 2 r2, r2 >= 1, and forces x != 0, the product formula |N(x)| = |P| Q with Q the product of w(x)^2 over the complex places turns the second hypothesis into c^r2 <= Q, so some complex place has w(x)^2 = N^2 W >= c with N = |y|^2, W = (N + 1)^2 - 4 (Re y)^2 and y = sigma g, and then y lies in the region of the right half-plane criterion or of the left half-plane criterion in radius form; c is the maximum of N^2 (4 - N)(3N - 2) and the supremum of N^2 W over the non-real y covered by neither criterion.",
        H("The norm and the real places of the multiplier"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2) and t <= 2 to 2 / t - 1. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k; these starts reach 1 or 2 for every multiplier. " +
                "For an embedding sigma of Q(lam) into C write y = sigma(lam), a conjugate of lam. " +
                "Two frozen criteria say that only the trivial list reaches 1 or 2 when one non-real conjugate lies in a region: " +
                "Re y > 0 and |y|^2 - Re y >= 3/2 (mirrorStep_hits_iff_of_right of MirrorConeCriterion); " +
                "Re y <= 0 and 1 + 2|y| < 2|y|^3 (mirrorStep_hits_iff_of_left of MirrorCubicIntegers, the radius form of the left half-plane classification).")),
            Paragraph(Text(
                "The question. The criteria above need the position of one non-real conjugate. " +
                "This module gives a criterion stated through the degree, the values of one element under the real embeddings and its norm, with no bound on the degree and without integrality. " +
                "The element is x = g^2 (1 - g^2), g the generator of Q(lam). A pair of non-real conjugates y, conj(y) contributes |y^2 (1 - y^2)|^2 to |N(x)|; when this factor is at least c, y lies in one of the two half-plane regions. " +
                "The absolute value of the norm is the product of the factors at all archimedean places, so a lower bound for the norm divided by the real factors forces one large complex factor.")),
            Paragraph(Text(
                "Literature. The statement is derived in this repository. Bounding the position of conjugates through the product formula for the norm is a routine method of algebraic number theory. " +
                "The search covered the mirror-line modules of this repository and their registered layers, and the pinned Mathlib, which supplies the product formula NumberField.InfinitePlace.prod_eq_abs_norm, its split NumberField.InfinitePlace.prod_eq_prod_mul_prod, the count NumberField.InfinitePlace.card_add_two_mul_card_eq_rank, the count NumberField.InfinitePlace.card_real_embeddings, the bijection NumberField.InfinitePlace.mkReal and NumberField.ComplexEmbedding.IsReal.embedding. " +
                "No source stating this result was found; not finding a source does not show that none exists. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-real-places-main"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_real_places"),
                H("Real-places theorem"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real, n the natural degree of its minimal polynomial over Q, R the number of ring homomorphisms from K = Q(lam) to R, g the generator of K, x = g^2 (1 - g^2) and c = 3011/96 + 581 sqrt(249)/288. " +
                        "Suppose R < n (hcx) and c^(n - R) P^2 <= N(x)^2 (hprod), where P is the finite product of sigma(x) over the ring homomorphisms sigma from K to R and N(x) is the norm of x from K to Q, read in R. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "The hypothesis hcx says that lam has a non-real conjugate; it also makes lam algebraic, since the minimal polynomial of a transcendental number is 0 and then n = 0. " +
                        "For algebraic lam, R is the number r1 of real conjugates and n - R = 2 r2 with r2 the number of pairs of non-real conjugates, so hprod reads c^(2 r2) P^2 <= N(x)^2; squares are used so that no absolute value appears.")),
                    Paragraph(Text(
                        "Proof. Step 1, algebraicity and counting. By hcx, n >= 1, so the minimal polynomial is non-zero, lam is algebraic over Q and K is a number field with r1' real and r2 complex places, r1' + 2 r2 = n (Mathlib). " +
                        "A ring homomorphism f from K to R gives the real complex embedding obtained by composing with R -> C, and a real complex embedding gives back f through its real part; this is a bijection, and real complex embeddings correspond to real places (mkReal). So R = r1', n - R = 2 r2, and r2 >= 1 by hcx. " +
                        "Step 2, x != 0. If x = 0 then g^2 = 0 or g^2 = 1, so lam is 0, 1 or -1, hence rational of degree 1; the inclusion of K into R is a ring homomorphism, so R >= 1, against hcx. " +
                        "Step 3, product formula. |N(x)| is the product of w(x) over the real places w and of w(x)^2 over the complex places w (Mathlib). At a real place w(x) = |sigma_w(x)|, so the real factor is |P|, and P != 0 because x != 0. With Q the product of w(x)^2 over the complex places, N(x)^2 = P^2 Q^2.")),
                    Paragraph(Text(
                        "Step 4, cancelling the real places. hprod gives c^(2 r2) P^2 <= P^2 Q^2 with P^2 > 0, so c^(2 r2) <= Q^2 and, since Q >= 0, c^r2 <= Q. " +
                        "Step 5, a large complex place. If every complex place had w(x)^2 < c, the factors being positive and r2 >= 1, then Q < c^r2, a contradiction. So some complex place has w(x)^2 >= c. " +
                        "Step 6, the complex place. With y = sigma_w(g) = a + b i, b != 0: a homomorphism into C that is real on the generator agrees with its complex conjugate, so it would define a real place. " +
                        "With N = |y|^2 and W = |1 - y|^2 |1 + y|^2 = (N + 1)^2 - 4 a^2, w(x)^2 = |y^2 (1 - y^2)|^2 = N^2 W.")),
                    Paragraph(Text(
                        "Step 7, core inequality: N^2 W >= c puts y in the right half-plane theorem or the left half-plane theorem. " +
                        "Write p(N) = N^2 (4 - N)(3N - 2), s = sqrt(249) and N* = (21 + s)/12. Then c = p(N*) and c - p(N) = (N - N*)^2 (3 (N - N')^2 + kappa) with N' = (7 - s)/12 and kappa = 17/8 + 7 s/24 - 3 N'^2 > 0, so p(N) <= c for every real N; this identity is exact and is the certificate used in the compiled proof. " +
                        "If Re y <= 0, then W <= (N + 1)^2, so (N (N + 1))^2 >= c > 31, N (N + 1) > 5.5, N > 1.89, |y| > 1.37, and 2|y|^3 = 2|y| N > 3.78|y| > 1 + 2|y|: this is the hypothesis of mirrorStep_hits_iff_of_left. " +
                        "If Re y > 0, suppose N - Re y < 3/2. For N <= 3/2, N^2 W <= N^2 (N + 1)^2 <= (15/4)^2 = 225/16 < 31 < c. For N > 3/2, Re y > N - 3/2 > 0 gives W < (N + 1)^2 - (2N - 3)^2 = (4 - N)(3N - 2), so N^2 W < p(N) <= c. " +
                        "Both contradict N^2 W >= c, so N - Re y >= 3/2; with y not real this is the hypothesis of mirrorStep_hits_iff_of_right.")),
                    Paragraph(Text(
                        "Earlier theorems used: mirrorStep_hits_iff_of_right of MirrorConeCriterion for the right half-plane; mirrorStep_hits_iff_of_left of MirrorCubicIntegers for the left half-plane. " +
                        "The degree-3 classification of MirrorCubicIntegers and mirrorStep_hits_iff of MirrorLineAddress are not used.")),
                    Paragraph(Text(
                        "Necessity of hcx. For lam = 1, n = R = 1 and x = 0, so hprod reads 0 <= 0. The start 3 goes to 1 in one step and is not on the trivial list, since 8 (-2)^k = 5 has no solution; the start 28/13 reaches 2 in seven steps (28/13, 2/13, 12, 10, 8, 6, 4, 2), and this orbit with lam = 1 is compiled in the registration of this theorem. " +
                        "An example of degree 2: for either root lam of 169 X^2 - 440 X + 286, both conjugates are real, so n - R = 0 and P = N(x), and hprod holds with equality; the start 35800/16041 reaches 2 in five steps and is not on the trivial list (exact computation, not compiled). " +
                        "Necessity of hprod. Let lam, about 2.8312, be the real root of X^3 - 2 X^2 - 2 X - 1, irreducible with discriminant -83, so R = 1 < 3. " +
                        "Then 3 -> lam -> lam (lam - 2) -> lam^3 - 2 lam^2 - 2 lam = 1 reaches 1 in three steps, and 3 is not on the trivial list. " +
                        "Here N(x) = N(g)^2 N(1 - g) N(1 + g) = 1 * (-4) * 2 = -8 and the real value of x is about -56.23, so c^2 * 56.23^2 <= 64 fails (hand derivation, not compiled).")),
                    Paragraph(Text(
                        "Range of the argument. Given hcx, x != 0 and P != 0, so hprod is equivalent to Q >= c^r2: it replaces the factors at the real places and the norm by the quantities themselves. " +
                        "When Q < c^r2, the degree, the values at the real embeddings and the norm do not exclude that every complex factor is below c. " +
                        "The constant c is exact for the core inequality: on the set of non-real y covered by neither half-plane criterion the supremum of N^2 W is c, and it is not attained. " +
                        "The points with N = N* (about 3.06498) and Re y decreasing to N* - 3/2 (about 1.56498), where (Im y)^2 tends to about 0.6158, are covered by neither criterion and have N^2 W tending to c (hand derivation; c is about 63.19800472, high-precision reading). " +
                        "The hypothesis that some non-real embedding tau has |tau(x)|^2 >= c is weaker than hprod, but the theorem under it is a special case of the two frozen criteria through the core inequality; that step is used only inside this proof. hprod does not require knowing the position of the non-real conjugates.")),
                    Paragraph(Text(
                        "Special cases. On the interval [-rho, rho] with rho^2 = (1 + sqrt 2)/2 (rho about 1.0987), |r^2 (1 - r^2)| <= 1/4. " +
                        "So if lam has a non-real conjugate and all its real conjugates lie in [-rho, rho], then |P| <= 4^(-r1) and hprod follows from c^r2 <= 4^r1 |N(x)|. " +
                        "For an algebraic integer with x != 0, |N(x)| >= 1, so c^r2 <= 4^r1 suffices, in particular r1 >= 3 r2 since c < 64 (hand derivation). " +
                        "Example: the real roots of the irreducible quartic X^4 - 3 X^3 + 2 X^2 + 3 X - 2 have r1 = 2, r2 = 1 and |N(x)| = 4, the product of the real factors is about 0.02955 and c * 0.02955 is about 1.868 <= 4, so hprod holds (floating-point reading), while c^r2 > 4^r1.")),
                    Paragraph(Text(
                        "Outside the scope. Multipliers whose conjugates are all real, such as 1/sqrt 2, and transcendental multipliers do not satisfy hcx; part of the totally real case is handled by the frozen mirrorStep_hits_iff. " +
                        "Separate candidates, not part of this module: the frozen large-conjugate criterion needs |y| >= 3, while every non-real y covered by neither half-plane criterion has |y|^2 < 4, so it does not change c (hand derivation). " +
                        "Other test elements give similar criteria: |N(g)|^(2 mu) |N(1 - g^2)| for real mu >= 0; in the counting form r1 / r2 >= log_4 c, about 2.9909, of the integral special case, a floating-point scan of mu between 0.5 and 1.5 gives at best a ratio of about 2.985 (mu about 0.91). This needs an extremal inequality with a real exponent."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the main theorem carries the identification of the ring homs to R with the real places, the product formula for g^2 (1 - g^2), the cancellation of the real factors, the counting step over the complex places and the core inequality with the exact maximum of N^2 (4 - N)(3N - 2), and then applies the frozen half-plane criteria; " +
                "its private helpers (the bound N^2 (4 - N)(3N - 2) <= c, the core inequality, the formula for |y^2 (1 - y^2)|^2, the reality of an embedding that is real on the generator and the bijection between ring homs to R and real complex embeddings) are consumed by it.")))));
}
