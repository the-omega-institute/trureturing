using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorRealPlacesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorRealPlaces.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If lam is an algebraic integer of degree n whose real conjugates, lam included, are all less than 1 and whose number r1 of real embeddings satisfies 3 n <= 5 r1, that is at least three real conjugates for each pair of non-real conjugates, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; the proof bounds the norm of the algebraic integer x = g^2 (1 - g^2), g the generator of Q(lam): each real place contributes at most 1/4, so some complex place contributes N^2 W >= 64 with N = |y|^2 and W = (N + 1)^2 - 4 (Re y)^2, and then y lies in the region of the right half-plane criterion or of the left half-plane criterion in radius form.",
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
                "The hypothesis 3 n <= 5 r1 is 3 r2 <= r1: at least three real conjugates for each pair of non-real conjugates. " +
                "It covers, for instance, algebraic integers of degree at least 5 with exactly one pair of non-real conjugates, those with two pairs and at least six real conjugates, and the totally real case, where the conclusion comes from a real conjugate below -1 or lam <= 0. " +
                "It does not cover degree 3 with one real conjugate or degree 4 with two real conjugates and one non-real pair: there 3 r2 > r1.")),
            Paragraph(Text(
                "Literature. The statement is derived in this repository. Bounding the position of the conjugates of an algebraic integer by the fact that the absolute value of its norm is at least 1 is a routine method of algebraic number theory. " +
                "The search covered the mirror-line modules of this repository and their registered layers, and the pinned Mathlib, which supplies the product formula NumberField.InfinitePlace.prod_eq_abs_norm, the count NumberField.InfinitePlace.card_add_two_mul_card_eq_rank and the integrality of norms. " +
                "No source stating this result was found; not finding a source does not show that none exists. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-real-places-main"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_real_count"),
                H("Real-count theorem"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and integral over Z, with minimal polynomial over Q of degree n, let r1 be the number of ring homomorphisms from Q(lam) to R, and suppose 3 n <= 5 r1 and sigma(lam) < 1 for every such homomorphism sigma. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "The inclusion of Q(lam) into R is one of the homomorphisms, so the hypothesis contains lam < 1.")),
                    Paragraph(Text(
                        "Proof. If lam <= 0, or if some real embedding sends lam below -1, the frozen mirrorStep_hits_iff applies. Let lam > 0 and every real conjugate be at least -1. " +
                        "A real conjugate equal to -1 would make g + 1 = 0 in K = Q(lam), g the generator, against lam > 0; so every real conjugate lies in (-1, 1). " +
                        "Counting. K is a number field with r1' real and r2 complex places and r1' + 2 r2 = n. A real embedding gives a real place and different embeddings give different places, so r1 <= r1', and 3 n <= 5 r1 gives 3 r2 <= r1'. " +
                        "The norm. The element x = g^2 (1 - g^2) of K is an algebraic integer, and x != 0 since 0 < lam < 1. So the norm of x over Q is a non-zero integer, and by the product formula its absolute value, at least 1, is the product of w(x) over the real places w and of w(x)^2 over the complex places w.")),
                    Paragraph(Text(
                        "Real places. With r = sigma_w(g) in (-1, 1), w(x) = r^2 (1 - r^2) <= 1/4, and w(x) > 0 since x != 0. " +
                        "Complex places. With y = sigma_w(g), the factor is w(x)^2 = |y^2 (1 - y^2)|^2 = N^2 W, where N = |y|^2 and W = |1 - y|^2 |1 + y|^2 = (N + 1)^2 - 4 (Re y)^2. " +
                        "The number y is not real: a homomorphism into C that is real on the generator agrees with its complex conjugate, so it would define a real place. " +
                        "Counting step. If every complex place had N^2 W < 64, then for r2 = 0 the norm would be at most 4^(-r1') < 1 (r1' = n >= 1), and for r2 >= 1 it would be less than 4^(-r1') 64^r2 = 4^(3 r2 - r1') <= 1. Either way it would be below 1. So some complex place has N^2 W >= 64.")),
                    Paragraph(Text(
                        "Core inequality: N^2 W >= 64 puts y in the right half-plane theorem or the left half-plane theorem. " +
                        "If Re y <= 0, then W <= (N + 1)^2, so N (N + 1) >= 8, N > 2, |y| > 1, and 2|y|^3 = 2|y| N > 4|y| > 1 + 2|y|: this is the hypothesis of mirrorStep_hits_iff_of_left. " +
                        "If Re y > 0, suppose N - Re y < 3/2. For N <= 3/2, N^2 W <= N^2 (N + 1)^2 <= (15/4)^2 < 64. For N > 3/2, Re y > N - 3/2 > 0 gives W < (N + 1)^2 - (2N - 3)^2 = (4 - N)(3N - 2), and " +
                        "64 - N^2 (4 - N)(3N - 2) = 3N^4 - 14N^3 + 8N^2 + 64 = 3(N^2 - (7/3)N - 11/5)^2 + (73/15)(N - 231/73)^2 + 1366/1825 > 0. " +
                        "Both contradict N^2 W >= 64, so N - Re y >= 3/2; with y not real this is the hypothesis of mirrorStep_hits_iff_of_right. " +
                        "The sum-of-squares identity is exact and is the certificate used in the compiled proof.")),
                    Paragraph(Text(
                        "Earlier theorems used: mirrorStep_hits_iff of MirrorLineAddress for lam <= 0 and for a real conjugate below -1; mirrorStep_hits_iff_of_right of MirrorConeCriterion for the right half-plane; mirrorStep_hits_iff_of_left of MirrorCubicIntegers for the left half-plane. " +
                        "The degree-3 classification of MirrorCubicIntegers is not used.")),
                    Paragraph(Text(
                        "Necessity of the hypotheses. " +
                        "Integrality cannot be dropped: for lam = 1/2 (degree 1, r1 = 1, 3 <= 5, real conjugate 1/2 < 1) the start 4 goes to 1 in one step, and 4 is not on the trivial list, since 12 (-2)^k = 6 has no solution (hand computation). " +
                        "The hypothesis on the real conjugates cannot be dropped, and < 1 cannot be relaxed to <= 1: lam = 2 - sqrt 2 has degree 2, r1 = 2 and 6 <= 10, its conjugate 2 + sqrt 2 exceeds 1, and 28/13 reaches 2 in five steps; the orbit is compiled in the frozen MirrorLargeConjugate, the count r1 = 2 is a hand computation. " +
                        "For lam = 1 the start 4 goes to 2 and the start 28/13 reaches 2 in seven steps (28/13, 2/13, 12, 10, 8, 6, 4, 2); the case lam = 1 with the start 28/13 is compiled in the registration of this theorem. " +
                        "Whether 3 n <= 5 r1 is necessary is not known: without it the statement becomes the general question whether every algebraic integer whose real conjugates are all below 1 has only the trivial list. " +
                        "Degrees 3 and 4 with one non-real pair, where the count fails, are treated separately (MirrorCubicIntegers for degree at most 3).")),
                    Paragraph(Text(
                        "The constant 3 in the count is not claimed to be optimal, but this argument does not reach a smaller integer ratio. " +
                        "Floating-point readings, not proofs: on the set of non-real y covered by neither half-plane criterion, the supremum of N^2 W is about 63.196 (near Re y about 1.564, |y|^2 about 3.064), about 1.3% below 64; " +
                        "a pair of non-real conjugates balanced by k real conjugates then needs 4^k > 63.196, that is k > 2.991. " +
                        "Test elements of the form g^(2 mu) (1 - g^2) with mu scanned between 0.5 and 1.5 give at best a ratio of about 2.985 (mu about 0.91). " +
                        "Further floating-point readings: 3N^4 - 14N^3 + 8N^2 + 64 has minimum about 0.802 on [-10, 10] (near N about 3.065), and among the 207,077 monic integer quintics with coefficients |c4| <= 7, |c3| <= 21, |c2| <= 29, |c1| <= 19, 1 <= |c0| <= 5 with three real roots in (-1, 1), one of them positive, and one non-real pair, every non-real root lies in one of the two criteria, with smallest N^2 W about 96.14.")),
                    Paragraph(Text(
                        "Degree four with two real conjugates needs another argument: one non-real pair balanced by two real conjugates leaves the three integer constraints from P(0), P(1), P(-1) satisfiable in the uncovered range (floating-point reading: all three quantities can be at least 1.1 simultaneously), so parity and the integrality of the coefficients are needed there. " +
                        "The conclusion cannot be turned into an equivalence with the existence of a real conjugate at least 1: such a conjugate does not by itself give a start off the trivial list, and this module makes no claim about multipliers with such a conjugate."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the main theorem carries the norm estimate for g^2 (1 - g^2) over the archimedean places, the counting step and the polynomial inequality of the core step, and then applies the frozen half-plane criteria; " +
                "its private helpers (the core inequality, the formula for |y^2 (1 - y^2)|^2 and the reality of an embedding that is real on the generator) are consumed by it.")))));
}
