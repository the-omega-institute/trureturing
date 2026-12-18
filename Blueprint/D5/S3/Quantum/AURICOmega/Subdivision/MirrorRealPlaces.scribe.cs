using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorRealPlacesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorRealPlaces.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If lam is an algebraic integer of degree n whose real conjugates, lam included, are all less than 1 and whose numbers r1 of real embeddings and r2 = (n - r1)/2 of pairs of non-real conjugates satisfy c^r2 <= 4^r1 with c = 3011/96 + 581 sqrt(249)/288, about 63.198, in particular whenever r1 >= 3 r2, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; the proof bounds the norm of the algebraic integer x = g^2 (1 - g^2), g the generator of Q(lam): each real place contributes at most 1/4, so some complex place contributes N^2 W >= c with N = |y|^2 and W = (N + 1)^2 - 4 (Re y)^2, and then y lies in the region of the right half-plane criterion or of the left half-plane criterion in radius form; c is the maximum of N^2 (4 - N)(3N - 2) and the supremum of N^2 W over the non-real y covered by neither criterion.",
        H("Algebraic integers with many real conjugates below one"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2) and t <= 2 to 2 / t - 1. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k; these starts reach 1 or 2 for every multiplier. " +
                "For an embedding sigma of Q(lam) into C or R write y = sigma(lam), a conjugate of lam. " +
                "The frozen criteria say that only the trivial list reaches 1 or 2 when one conjugate lies in a region: lam <= 0 or a real conjugate y < -1 (mirrorStep_hits_iff of MirrorLineAddress); " +
                "a non-real y with Re y > 0 and |y|^2 - Re y >= 3/2 (mirrorStep_hits_iff_of_right of MirrorConeCriterion); " +
                "Re y <= 0 and 1 + 2|y| < 2|y|^3 (mirrorStep_hits_iff_of_left of MirrorCubicIntegers, the radius form of the left half-plane classification).")),
            Paragraph(Text(
                "The question. MirrorCubicIntegers gives the trivial list for algebraic integers of degree at most 3 whose real conjugates are all below 1, by a case analysis on the coefficients of the minimal polynomial; such an analysis grows with the degree. " +
                "This module gives a statement without a bound on the degree, in terms of the number of real conjugates. " +
                "Let n be the degree of lam, r1 the number of embeddings of Q(lam) into R and r2 the number of pairs of non-real conjugates, so n = r1 + 2 r2. " +
                "The hypothesis is c^(n - r1) <= 16^r1 with c = 3011/96 + 581 sqrt(249)/288, about 63.198; since n - r1 = 2 r2 it reads c^r2 <= 4^r1. Because 1 <= c < 64 = 4^3 it holds whenever r1 >= 3 r2, that is with at least three real conjugates for each pair of non-real conjugates. " +
                "It covers, for instance, algebraic integers of degree at least 5 with exactly one pair of non-real conjugates, those with two pairs and at least six real conjugates, and the totally real case, where the conclusion comes from a real conjugate below -1 or lam <= 0. " +
                "It does not cover degree 3 with one real conjugate or degree 4 with two real conjugates and one non-real pair: there c^r2 = c exceeds 4^r1 = 4 or 16.")),
            Paragraph(Text(
                "Literature. The statement is derived in this repository. Bounding the position of the conjugates of an algebraic integer by the fact that the absolute value of its norm is at least 1 is a routine method of algebraic number theory. " +
                "The search covered the mirror-line modules of this repository and their registered layers, and the pinned Mathlib, which supplies the product formula NumberField.InfinitePlace.prod_eq_abs_norm, the count NumberField.InfinitePlace.card_add_two_mul_card_eq_rank and the norm on the ring of integers (NumberField.RingOfIntegers, Algebra.coe_norm_int, Algebra.norm_ne_zero_iff, Int.one_le_abs). " +
                "No source stating this result was found; not finding a source does not show that none exists. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-real-places-main"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_real_count"),
                H("Real-count theorem"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and integral over Z, with minimal polynomial over Q of degree n, let r1 be the number of ring homomorphisms from Q(lam) to R, and suppose c^(n - r1) <= 16^r1 with c = 3011/96 + 581 sqrt(249)/288, and sigma(lam) < 1 for every such homomorphism sigma. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "The inclusion of Q(lam) into R is one of the homomorphisms, so the hypothesis contains lam < 1. " +
                        "The number n - r1 is twice the number r2 of pairs of non-real conjugates, so the count hypothesis is c^r2 <= 4^r1; it follows from 3 r2 <= r1, equivalently 3 n <= 5 r1, because 1 <= c < 64.")),
                    Paragraph(Text(
                        "Proof. If lam <= 0, or if some real embedding sends lam below -1, the frozen mirrorStep_hits_iff applies. Let lam > 0 and every real conjugate be at least -1. " +
                        "A real conjugate equal to -1 would make g + 1 = 0 in K = Q(lam), g the generator, against lam > 0; so every real conjugate lies in (-1, 1). " +
                        "Counting. K is a number field with r1' real and r2 complex places and r1' + 2 r2 = n. A real embedding gives a real place and different embeddings give different places, so r1 <= r1' and n - r1 >= 2 r2. Since c >= 1, the hypothesis gives c^(2 r2) <= c^(n - r1) <= 16^r1 <= 16^r1', and taking square roots c^r2 <= 4^r1'. " +
                        "The norm. The element x = g^2 (1 - g^2) of K is an algebraic integer, and x != 0 since 0 < lam < 1. So the norm of x over Q is a non-zero integer, and by the product formula its absolute value, at least 1, is the product of w(x) over the real places w and of w(x)^2 over the complex places w.")),
                    Paragraph(Text(
                        "Real places. With r = sigma_w(g) in (-1, 1), w(x) = r^2 (1 - r^2) <= 1/4, and w(x) > 0 since x != 0. " +
                        "Complex places. With y = sigma_w(g), the factor is w(x)^2 = |y^2 (1 - y^2)|^2 = N^2 W, where N = |y|^2 and W = |1 - y|^2 |1 + y|^2 = (N + 1)^2 - 4 (Re y)^2. " +
                        "The number y is not real: a homomorphism into C that is real on the generator agrees with its complex conjugate, so it would define a real place. " +
                        "Counting step. If every complex place had N^2 W < c, then for r2 = 0 the norm would be at most 4^(-r1') < 1 (r1' = n >= 1), and for r2 >= 1 it would be less than 4^(-r1') c^r2 <= 1. Either way it would be below 1. So some complex place has N^2 W >= c.")),
                    Paragraph(Text(
                        "Core inequality: N^2 W >= c puts y in the right half-plane theorem or the left half-plane theorem. " +
                        "Write p(N) = N^2 (4 - N)(3N - 2), s = sqrt(249) and N* = (21 + s)/12. Then c = p(N*) and c - p(N) = (N - N*)^2 (3 (N - N')^2 + kappa) with N' = (7 - s)/12 and kappa = 17/8 + 7 s/24 - 3 N'^2 > 0, so p(N) <= c for every real N; this identity is exact and is the certificate used in the compiled proof. " +
                        "If Re y <= 0, then W <= (N + 1)^2, so (N (N + 1))^2 >= c > 31, N (N + 1) > 5.5, N > 1.89, |y| > 1.37, and 2|y|^3 = 2|y| N > 3.78|y| > 1 + 2|y|: this is the hypothesis of mirrorStep_hits_iff_of_left. " +
                        "If Re y > 0, suppose N - Re y < 3/2. For N <= 3/2, N^2 W <= N^2 (N + 1)^2 <= (15/4)^2 = 225/16 < 31 < c. For N > 3/2, Re y > N - 3/2 > 0 gives W < (N + 1)^2 - (2N - 3)^2 = (4 - N)(3N - 2), so N^2 W < p(N) <= c. " +
                        "Both contradict N^2 W >= c, so N - Re y >= 3/2; with y not real this is the hypothesis of mirrorStep_hits_iff_of_right.")),
                    Paragraph(Text(
                        "Earlier theorems used: mirrorStep_hits_iff of MirrorLineAddress for lam <= 0 and for a real conjugate below -1; mirrorStep_hits_iff_of_right of MirrorConeCriterion for the right half-plane; mirrorStep_hits_iff_of_left of MirrorCubicIntegers for the left half-plane. " +
                        "The degree-3 classification of MirrorCubicIntegers is not used.")),
                    Paragraph(Text(
                        "Necessity of the hypotheses. " +
                        "Integrality cannot be dropped: for lam = 1/2 (degree 1, r1 = 1, the count hypothesis reads 1 <= 16, real conjugate 1/2 < 1) the start 4 goes to 1 in one step, and 4 is not on the trivial list, since 12 (-2)^k = 6 has no solution (hand computation). " +
                        "The hypothesis on the real conjugates cannot be dropped: lam = 2 - sqrt 2 has degree 2 and r1 = 2, so the count hypothesis reads 1 <= 256, its conjugate 2 + sqrt 2 exceeds 1, and 28/13 reaches 2 in five steps; the orbit is compiled in the frozen MirrorLargeConjugate, the count r1 = 2 is a hand computation. " +
                        "In that hypothesis < 1 cannot be relaxed to <= 1: for lam = 1 the start 4 goes to 2 in one step (hand computation) and the start 28/13 reaches 2 in seven steps (28/13, 2/13, 12, 10, 8, 6, 4, 2); the case lam = 1 with the start 28/13 is compiled in the registration of this theorem. " +
                        "Whether the count hypothesis is necessary is not known: without it the statement becomes the general question whether every algebraic integer whose real conjugates are all below 1 has only the trivial list. " +
                        "Degree 3 with one non-real pair, where the count fails, is covered by MirrorCubicIntegers; degree 4 with one non-real pair is not covered by a frozen module.")),
                    Paragraph(Text(
                        "The count hypothesis is the exact range of this argument. " +
                        "On the set of non-real y covered by neither half-plane criterion the supremum of N^2 W is exactly c: the bound N^2 W < c on that set is the core inequality, and the points with N = N* (about 3.06498) and Re y decreasing to N* - 3/2 (about 1.56498), where (Im y)^2 tends to about 0.6158, are covered by neither criterion and have N^2 W tending to c (hand derivation; the supremum is not attained; c is about 63.19800472). " +
                        "The factor of a real place has supremum exactly 1/4, attained at r^2 = 1/2. " +
                        "So with the test element g^2 (1 - g^2) and these two criteria, the norm inequality gives a contradiction exactly when c^r2 <= 4^r1, that is when r1 / r2 >= log_4 c, about 2.9909035527 (high-precision reading). " +
                        "The pairs (r1, r2) with r1 < 3 r2 that satisfy it start with (329, 110), of degree 549, followed by (332, 111); (326, 109) does not satisfy it (high-precision computation, not compiled). " +
                        "This describes the range of the argument; it does not say that the conclusion fails when c^r2 > 4^r1. " +
                        "The frozen large-conjugate criterion needs |y| >= 3, while every non-real y covered by neither half-plane criterion has |y|^2 < 4, so it does not change c (hand derivation). " +
                        "A different test element is a separate candidate and not part of this module: |N(g)|^(2 mu) |N(1 - g^2)| >= 1 holds for every real mu >= 0, and a floating-point scan of mu between 0.5 and 1.5 gives at best a ratio of about 2.985 (mu about 0.91). " +
                        "A floating-point reading on instances of small degree: among the 207,077 monic integer quintics with coefficients |c4| <= 7, |c3| <= 21, |c2| <= 29, |c1| <= 19, 1 <= |c0| <= 5 with three real roots in (-1, 1), one of them positive, and one non-real pair, every non-real root lies in one of the two criteria, with smallest N^2 W about 96.14.")),
                    Paragraph(Text(
                        "Degree four with two real conjugates and one non-real pair is not reached by this argument: there c > 4^2, and the three integer constraints from P(0), P(1), P(-1) are satisfiable in the uncovered range (floating-point reading: all three quantities can be at least 1.1 simultaneously), so the norm bounds for g, 1 - g and 1 + g alone do not decide that case. " +
                        "The conclusion cannot be turned into an equivalence with the existence of a real conjugate at least 1: such a conjugate does not by itself give a start off the trivial list, and this module makes no claim about multipliers with such a conjugate."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the main theorem carries the norm estimate for g^2 (1 - g^2) over the archimedean places, the counting step and the core inequality with the exact maximum of N^2 (4 - N)(3N - 2), and then applies the frozen half-plane criteria; " +
                "its private helpers (the bound N^2 (4 - N)(3N - 2) <= c, the core inequality, the formula for |y^2 (1 - y^2)|^2 and the reality of an embedding that is real on the generator) are consumed by it.")))));
}
