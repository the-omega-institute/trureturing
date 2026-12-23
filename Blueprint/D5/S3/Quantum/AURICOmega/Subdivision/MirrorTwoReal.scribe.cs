using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorTwoRealDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorTwoReal.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If two real embeddings of Q(lam) send lam to different values y1, y2 with y1 > 1 and 3 (y1 - 1)(y2 - 1) >= 2, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; the proof applies the frozen ray criterion to the set of field elements whose two images a, b satisfy 0 < a, 0 < b <= 2 y2 / (y2 - 1), b / y2 < a / y1, y1 (1 + a) < y2 (1 + b) and a - b < 3 (y2 - y1) for y1 < y2; consequently the same holds for every real lam of degree d >= 2 over Q all of whose complex conjugates are real and greater than 1 and whose norm satisfies N(lam - 1)^2 >= (2/3)^d, in particular whenever N(lam - 1) >= 2/3 and for every such algebraic integer, through the two largest factors of that norm.",
        H("Two real conjugates above one"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2) and t <= 2 to 2 / t - 1. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k; these starts reach 1 or 2 for every multiplier. " +
                "Write g for the generator lam of Q(lam) and, for an embedding sigma of Q(lam), y = sigma(g), a conjugate of lam. " +
                "The frozen ray criterion mirrorStep_hits_iff_of_ray of MirrorConjugateDisc gives the trivial list as soon as some embedding sigma and some set U containing 1 and 2, mapped into itself by s -> sigma(g)^(-1) s + 2 and by s -> 2 / (s + 1), miss the ray sigma(g) x, x a positive rational.")),
            Paragraph(Text(
                "The question. The frozen criteria of this directory that carry a concrete hypothesis on conjugates each constrain one conjugate: it must be non-real (MirrorLargeConjugate, MirrorConeCriterion), or have real part at most 0 (MirrorLineAddress, MirrorConjugateDisc, MirrorOneDiscExact, MirrorCubicIntegers), or, for the cubic integer criterion of MirrorCubicIntegers, every real conjugate must be below 1; the other frozen criteria take an abstract invariant set, cover or return map, or transfer the statement along a real embedding. " +
                "None of the concrete hypotheses is met by a multiplier all of whose conjugates are real and greater than 1, such as a root of X^2 - 5X + 5. " +
                "That some real conjugate exceeds 1 is not sufficient for the trivial list: for lam = 2 + sqrt 2 the start 28/13, which is not on the trivial list, reaches 2 in five steps, through (4 + 2 sqrt 2)/13, 12 - 13 sqrt 2 / 2, 7 - 3 sqrt 2 and 4 - sqrt 2 (exact computation, not compiled); the other conjugate 2 - sqrt 2 lies in (0, 1). " +
                "This module gives the first criterion that uses two conjugates jointly: one address q = 2 + x runs along one orbit in each of two real worlds y1 != y2, both above 1, and the same backward word w leading to 1 or 2 would give w_{y1}(s0) / y1 = x = w_{y2}(s0) / y2. " +
                "The proof shows that under 3 (y1 - 1)(y2 - 1) >= 2 the difference w_{y1}(s0) / y1 - w_{y2}(s0) / y2 keeps one sign for every word and never vanishes.")),
            Paragraph(Text(
                "Literature. The statements of this module are derived in this repository. " +
                "No source stating them was found; not finding a source does not show that none exists. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-two-real-main"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_two_real"),
                H("Two real conjugates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and sigma_1, sigma_2 embeddings of Q(lam) into R with y1 = sigma_1(g) > 1, y1 != y2 = sigma_2(g) and 3 (y1 - 1)(y2 - 1) >= 2. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "No integrality and no bound on the degree of lam is assumed.")),
                    Paragraph(Text(
                        "Proof. From y1 - 1 > 0 and (y1 - 1)(y2 - 1) >= 2/3 > 0 follows y2 > 1. The hypotheses are symmetric in sigma_1 and sigma_2, so by y1 != y2 assume y1 < y2. " +
                        "Put D = y2 - y1 > 0 and F = 2 y2 / (y2 - 1). Apply the ray criterion with L = Q(lam), sigma the identity, and U the set of s in Q(lam) whose images a = sigma_1(s), b = sigma_2(s) satisfy " +
                        "the box 0 < a, 0 < b <= F and the three order relations (P1) b / y2 < a / y1, (P2) y1 (1 + a) < y2 (1 + b), (P3) a - b < 3 D.")),
                    Paragraph(Text(
                        "1 and 2 lie in U: for a = b = c in {1, 2} the three relations read 1/y2 < 1/y1, y1 < y2 and 0 < 3D, and F > 2. " +
                        "The step s -> g^(-1) s + 2 maps (a, b) to (2 + a/y1, 2 + b/y2). The box is kept since 2 + F/y2 = F. " +
                        "P1 follows from 1/y2 < 1/y1 and 0 < b/y2 < a/y1. The new P2 is 3 y1 + a < 3 y2 + b, which is the old P3. " +
                        "The new P3 is a/y1 - b/y2 < 3D: by the old P3, a/y1 - b/y2 < (b + 3D)/y1 - b/y2 = D (b + 3 y2) / (y1 y2), and b + 3 y2 <= 3 y1 y2 is b <= 3 y2 (y1 - 1), which follows from b <= F. " +
                        "The hypothesis 3 (y1 - 1)(y2 - 1) >= 2 enters the proof in two places: it gives y2 > 1, and here it is the inequality 2 y2 / (y2 - 1) <= 3 y2 (y1 - 1).")),
                    Paragraph(Text(
                        "The step s -> 2 / (s + 1) maps (a, b) to (2/(1 + a), 2/(1 + b)). The box is kept since 2/(1 + b) < 2 < F. " +
                        "The new P1 is 2/(y2 (1 + b)) < 2/(y1 (1 + a)), which is the old P2. " +
                        "After cross-multiplication the new P2 has difference D (1 + a)(1 + b) + 2 (D + (a y2 - b y1)), positive by the old P1. " +
                        "The new P3 is 2 (b - a) < 3D (1 + a)(1 + b): the old P1 gives (b - a) y1 < a D, so 2 (b - a) < 2 a D < 3D (1 + a)(1 + b). " +
                        "The ray: sigma_i(g x) = y_i x, and P1 at (y1 x, y2 x) reads x < x. So no point of the ray lies in U, and the ray criterion gives the conclusion.")),
                    Paragraph(Text(
                        "Necessity of the hypotheses. " +
                        "The constant 2 cannot be replaced by any number below 1.99997 (the exact examples that follow), and a hand derivation identifies 2 as the limit of this family; that every constant below 2 fails would also need an irreducible example for every large k, which is not established here. " +
                        "In the family of words made of k steps s -> 2 + s/z followed by one step s -> 2/(1 + s), the following exceptions were computed (exact computation, not compiled: exact polynomials, irreducibility over Q, and exact orbits in the quotient field Q[X]/(P) with branch decisions from high-precision floating-point values that agree for both roots; the roots themselves are floating-point readings). " +
                        "For k = 12: 72 X^12 - 191 X^11 + 48 (X^10 + X^9 + ... + X + 1), real roots above 1 about 1.691062 and 1.955497, 3 (y1 - 1)(y2 - 1) about 1.98092, start 526/239, 14 steps to 2 under both roots. " +
                        "For k = 16: 303 X^16 - 798 X^15 + 202 (X^14 + X^13 + ... + X + 1), real roots about 1.79126557 and 1.84167979, product about 1.99797673, start 1101/500, 18 steps to 2 under both roots. " +
                        "For k = 24: an irreducible polynomial of degree 24, real roots about 1.74992819 and 1.88896150, product about 1.99997187, start 27521/12500, 26 steps to 2 under both roots. " +
                        "None of these starts is on the trivial list. " +
                        "Hand derivation of the limit: as k grows the word tends to g_inf(z) = 2 (z - 1) / (z (3z - 1)), and g_inf(y1) = g_inf(y2) with y1 != y2 holds exactly when 3 (y1 - 1)(y2 - 1) = 2; the exceptional pairs for finite k approach this curve from the side below 2, as the three examples above show. " +
                        "None of these multipliers is an algebraic integer, and none has all conjugates real.")),
                    Paragraph(Text(
                        "y1 > 1 cannot be dropped (exact computation, not compiled): lam = (1 + sqrt 11)/10, about 0.4317, a root of 10 X^2 - 2X - 1 with the other root (1 - sqrt 11)/10, about -0.2317, has both conjugates below 1 and 3 (y1 - 1)(y2 - 1) = 21/10 >= 2, while the start 12, which is not on the trivial list, goes to 1 + sqrt 11 and then to 1. " +
                        "y1 != y2 cannot be dropped: for lam = 2 and sigma_1 = sigma_2 the start 3 goes to 2 in one step and 3 is not on the trivial list; this example is compiled in the registration of this theorem. " +
                        "The hypothesis y2 > 1 is not stated because it follows from the others; the compiled proof derives it. " +
                        "Whether one real conjugate above 1 together with a non-real conjugate gives a criterion is a different statement that needs another invariant; this module does not address it."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-two-real-totally-real"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_totally_real"),
                H("Totally real conjugates above one with a norm bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real with minimal polynomial over Q of degree at least 2, suppose every embedding sigma of Q(lam) into C sends g to a real number greater than 1, and suppose the norm N(g - 1) of g - 1 from Q(lam) to Q satisfies N(g - 1)^2 >= (2/3)^d, where d is the degree of lam over Q. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "No integrality is assumed; the degree bound already makes lam algebraic. " +
                        "If P is the primitive integer minimal polynomial of lam with leading coefficient a > 0, then N(g - 1) = |P(1)| / a, so the norm condition reads 3^d P(1)^2 >= 2^d a^2 (hand derivation). " +
                        "The condition holds whenever 3 N(g - 1) >= 2 (for N >= 1 because (2/3)^d <= 1, for 2/3 <= N < 1 because N^2 >= N^d >= (2/3)^d), in particular for an algebraic integer whose conjugates are all real and greater than 1, whose norm is a positive integer; for d = 2 it is the hypothesis of the two real conjugates theorem. " +
                        "Examples: X^2 - 5X + 5 (roots about 1.382 and 3.618), X^2 - 6X + 6 (about 1.268 and 4.732), X^3 - 8X^2 + 19X - 13 (about 1.198, 2.555 and 4.247), and the non-integral 2X^2 - 10X + 11 (roots about 1.634 and 3.366, N(g - 1) = 3/2). " +
                        "5X^3 - 31X^2 + 60X - 37 is irreducible over Q with three real roots, about 1.416412, 1.687372 and 3.096216, all greater than 1, and N(g - 1) = 3/5 < 2/3, while (3/5)^2 = 9/25 >= 8/27 (exact computation for irreducibility, the number of real roots and P(1) = -3; root values in floating point; not compiled). " +
                        "X^2 - TX + n with integers T, n has two distinct real roots, both above 1, exactly when 2 < T <= n and T^2 > 4n (hand derivation).")),
                    Paragraph(Text(
                        "Proof. The degree bound makes lam algebraic over Q, so K = Q(lam) has finite degree d >= 2. " +
                        "The norm N(g - 1) equals the product of sigma(g) - 1 over the d embeddings sigma of K into C (Algebra.norm_eq_prod_embeddings of Mathlib); by hypothesis each factor is a positive real p_sigma = Re sigma(g) - 1, so N(g - 1) is the product of the p_sigma and (prod p)^2 >= (2/3)^d. " +
                        "Distinct embeddings take distinct values at g. Take sigma_a with the largest p and sigma_b with the largest p among the others: prod p <= p_a p_b^(d-1), so (prod p)^2 <= p_a^2 p_b^(2d-2) <= (p_a p_b)^d because p_b <= p_a. " +
                        "Hence (p_a p_b)^d >= (2/3)^d and 3 p_a p_b >= 2. " +
                        "The numbers Re sigma_a(g) and Re sigma_b(g) are real roots of the minimal polynomial of lam over Q; algHomAdjoinIntegralEquiv of Mathlib gives real embeddings with these values, and the two real conjugates theorem applies.")),
                    Paragraph(Text(
                        "Necessity of the hypotheses. " +
                        "The degree bound cannot be dropped: lam = 2 has degree 1, its only conjugate 2 is greater than 1 and N(g - 1) = 1, so the norm condition holds for every degree, while the start 3 goes to 2 in one step and is not on the trivial list; this example is compiled in the registration of this theorem. " +
                        "That all conjugates are real cannot be dropped (exact computation, not compiled): the real root lam, about 1.8393, of X^3 - X^2 - X - 1 has a pair of non-real conjugates of modulus about 0.737, N(g - 1) = 2 and the norm condition reads 8/27 <= 4, and the start 4 reaches 2 in three steps (4, 2 lam, 2 lam^2 - 2 lam, 2) while it is not on the trivial list. " +
                        "Greater than 1 cannot be relaxed to real (exact computation, not compiled): lam = (1 + sqrt 11)/10, a root of 10 X^2 - 2X - 1, has the two real conjugates about 0.4317 and -0.2317, N(g - 1) = 7/10 and the norm condition reads 4/9 <= 49/100, while the start 12, which is not on the trivial list, goes to 1 + sqrt 11 and then to 1. " +
                        "The norm bound cannot be dropped (exact computation, not compiled): 6400 X^2 - 14443 X + 8080 is irreducible over Q (its discriminant 1752249 is not a square), its roots, about 1.0249433 and 1.2317754, are real and greater than 1, and N(g - 1) = 37/6400, and (37/6400)^2 < 4/9, so the norm condition fails; the start 11606858/5157029 is not on the trivial list and reaches 1 in exactly 5 steps under both roots, the branch of every step decided exactly in the quotient field. " +
                        "So real conjugates above 1 and degree at least 2 do not give the conclusion without a lower bound on N(g - 1). " +
                        "The norm condition is the exact range of this argument in terms of the norm and the degree: d positive reals with product N have two largest factors with product at least N^(2/d), with equality when all are equal, so N^(2/d) >= 2/3 is the weakest condition on N and d under which the two real conjugates theorem applies to the two largest factors (hand derivation). " +
                        "Whether the constant 2/3 is optimal in this totally real form is not known: for degree 2 the norm condition is the hypothesis of the two real conjugates theorem, the exceptions that approach its constant 2 are not totally real, and the quadratic exception above has norm far below 2/3.")),
                    Paragraph(Text(
                        "This is not the strongest consequence of the two real conjugates theorem. Among totally real cubic algebraic integers with exactly one conjugate in (-1, 1) and the other two above 1, that theorem covers those with 3 (y2 - 1)(y3 - 1) >= 2. " +
                        "Among the irreducible cubics of this kind with coefficients of absolute value at most 9 there are 247; 225 satisfy the condition and 22 do not (computation, not compiled). " +
                        "The 22 all have |P(1)| = 1 and the third root in (-1, -1/2), for example X^3 - 5X^2 + 2X + 3. In floating-point experiments no start off the trivial list reached 1 or 2 for them, but there is no proof; these 22 cubics are open. " +
                        "Hand derivation of this description: with y1 the conjugate in (-1, 1), (y2 - 1)(y3 - 1) = |P(1)| / (1 - y1), which is greater than 1 when |P(1)| >= 2 and is below 2/3 exactly when y1 < -1/2 if |P(1)| = 1. " +
                        "A statement for this mixed case needs a grouping of the embeddings (a norm bound together with a bound on the distance of the remaining conjugates from 1) and is a separate candidate, not part of this module."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the two real conjugates theorem carries the joint invariant P1 - P3 with the box and the three invariance steps, applied through the frozen ray criterion; " +
                "the totally real theorem carries the norm argument and the choice of the two largest factors, consumes the two real conjugates theorem, and takes its real embeddings from algHomAdjoinIntegralEquiv of Mathlib.")))));
}
