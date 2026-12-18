using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorCubicIntegersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorCubicIntegers.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If lam is an algebraic integer of degree at most 3 whose real conjugates, lam included, are all less than 1, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; the proof sorts the conjugates by the coefficients of the minimal polynomial over Z: a real conjugate below -1 in degree two and in the totally real cubic case, the right half-plane criterion or the closed left half-plane criterion for a non-real pair, the left half-plane being reached through the radius form 1 + 2|y| < 2|y|^3 or through the polynomial X^3 + X^2 - 1, which is the only cubic left over; every root of the minimal polynomial over Z of an algebraic integer lam in a field of characteristic zero is the image of lam under an embedding of Q(lam).",
        H("Algebraic integers of degree at most three with real conjugates below one"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2) and t <= 2 to 2 / t - 1. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k; these starts reach 1 or 2 for every multiplier. " +
                "For an embedding sigma of Q(lam) into C or R write y = sigma(lam), a conjugate of lam. " +
                "The frozen criteria say that only the trivial list reaches 1 or 2 when one conjugate lies in a region: lam <= 0 or a real conjugate y < -1 (mirrorStep_hits_iff of MirrorLineAddress); " +
                "a non-real y with Re y > 0 and |y|^2 - Re y >= 3/2 (mirrorStep_hits_iff_of_right of MirrorConeCriterion); " +
                "Re y <= 0 together with the two inequalities (Im y)^2 < N^2 + x N and |y|^3 + 2 N^2 + 3 x N < 2 N^3 + 2 x N^2 + 4 x^2 N + 4 x^3, where x = Re y and N = |y|^2 (mirrorStep_hits_iff_of_re_nonpos of MirrorOneDiscExact).")),
            Paragraph(Text(
                "The question. Each of these criteria asks the reader to find, for a given lam, a conjugate in a region. " +
                "This module gives the first statement about a whole class of multipliers: if lam is an algebraic integer of degree at most 3 and all its real conjugates, lam itself included, are less than 1, then only the trivial list reaches 1 or 2. " +
                "Read the other way: an algebraic integer of degree at most 3 with a rational start off the trivial list that reaches 1 or 2 has a real conjugate at least 1. " +
                "The multiplier 2 - sqrt 2, with the conjugate 2 + sqrt 2 and the start 28/13, shows that such multipliers exist.")),
            Paragraph(Text(
                "Literature. The statement is derived in this repository. Sorting the conjugates of an algebraic integer by the coefficients of its minimal polynomial is a routine method of algebraic number theory. " +
                "The search covered the frozen mirror-line modules of this repository and their registered layers, and the pinned Mathlib. " +
                "No source stating this result was found; not finding a source does not show that none exists. No novelty is claimed.")),
            Describe.Lean(
                DescribeId.Create("mirror-cubic-integers-main"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_cubic"),
                H("Cubic integers with real conjugates below one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and integral over Z, with minimal polynomial over Q of degree at most 3, and suppose sigma(lam) < 1 for every embedding sigma of Q(lam) into R. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "The inclusion of Q(lam) into R is one of the embeddings, so the hypothesis contains lam < 1.")),
                    Paragraph(Text(
                        "Proof. If lam <= 0 the frozen mirrorStep_hits_iff applies; let 0 < lam < 1. Let P be the minimal polynomial of lam over Z; it is monic, its image over Q is the minimal polynomial over Q, and its degree d is 1, 2 or 3. " +
                        "Every real or complex root of P is a conjugate: by the lemma on roots and embeddings below it is sigma(lam) for an embedding sigma, so every real root of P is less than 1, and a real root below -1 settles the case by mirrorStep_hits_iff. " +
                        "Degree one: lam would be an integer in (0, 1). " +
                        "Degree two: P = X^2 + c_1 X + c_0 and the other root y = -c_1 - lam is real with lam y = c_0. If c_0 = 0, then lam = -c_1 is an integer in (0, 1); so |c_0| >= 1, |y| > 1, and y < 1 forces y < -1.")),
                    Paragraph(Text(
                        "Degree three. Write P = X^3 - e_1 X^2 + e_2 X - e_3. Then P = (X - lam)(X^2 - 2 x X + N) with x = (e_1 - lam) / 2 and N = lam^2 - e_1 lam + e_2 = e_3 / lam. " +
                        "If e_3 = 0, lam would be a root of the monic X^2 - e_1 X + e_2 of degree 2 < 3, against the minimality of P; so e_3 != 0 and |N| > 1. " +
                        "Three real roots (N <= x^2): the two further roots x + Y and x - Y, Y = sqrt(x^2 - N), have product N; if both lay in [-1, 1), their product would have |N| <= 1. So one of them is below -1.")),
                    Paragraph(Text(
                        "A non-real pair (N > x^2): the roots y = x + Y i and its conjugate, Y = sqrt(N - x^2) > 0, have Re y = x and |y|^2 = N; since N > 0, e_3 >= 1. Four cases. " +
                        "(R) x > 0 and N - x >= 3/2: mirrorStep_hits_iff_of_right. " +
                        "(K) x <= 0 and 1 + 2|y| < 2|y|^3: mirrorStep_hits_iff_of_left of this module, which verifies the two inequalities of mirrorStep_hits_iff_of_re_nonpos. " +
                        "(A) x > 0 and N - x < 3/2: impossible. " +
                        "(B) x <= 0 and 2|y|^3 <= 1 + 2|y|: only P = X^3 + X^2 - 1, whose complex roots satisfy the two inequalities of mirrorStep_hits_iff_of_re_nonpos directly. " +
                        "The complex root of X^3 + X^2 - 1 has real part about -0.8774, so the half-plane Re y <= -1 does not contain it; it is not in case (K) either, since |y| is about 1.1510 and 1 + 2|y|, about 3.302, exceeds 2|y|^3, about 3.049.")),
                    Paragraph(Text(
                        "Case (A) is impossible. From x^2 < N < 3/2 + x one gets x < (1 + sqrt 7) / 2 < 183/100 and N < 333/100. " +
                        "Hence e_3 = lam N lies in (0, 333/100), e_1 = lam + 2x in (0, 5) and e_2 = N + lam (e_1 - lam) in (0, 8). " +
                        "Each of the 4 * 3 * 7 integer triples with 1 <= e_1 <= 4, 1 <= e_3 <= 3 and 1 <= e_2 <= 7 is excluded on 0 < lam < 1 by three relations: the cubic equation, (i) N - x < 3/2, that is lam^2 - (e_1 + 3) lam + 2 e_3 < 0, and (ii) N > x^2, that is 4 e_3 > lam (e_1 - lam)^2. " +
                        "Grouped by (e_1, e_3): for (1, 2), (1, 3), (2, 2), (2, 3), (3, 3), (4, 3) relation (i) has no solution in (0, 1); " +
                        "for (1, 1), (2, 1), (3, 1), (3, 2) relation (i) bounds lam below (by about 0.586, 0.438, 0.354, 0.764) and e_2 = e_3 / lam + e_1 lam - lam^2 then lies strictly between two consecutive integers (1 and 2, 2 and 3, 3 and 4, 4 and 5); " +
                        "for (4, 2) relation (i) gives lam > 0.627, relation (ii) gives lam < 0.764, and e_2 lies strictly between 5 and 6; for (4, 1) relation (i) gives lam > 0.298 and relation (ii) gives lam < 0.291. " +
                        "The last row needs (ii): the reducible x^3 - 4 x^2 + 4 x - 1 = (x - 1)(x^2 - 3x + 1) has the root (3 - sqrt 5) / 2 in (0, 1) and satisfies (i) there. " +
                        "These thresholds are floating-point readings rechecked for this text; the compiled proof excludes each triple directly.")),
                    Paragraph(Text(
                        "Case (B) leaves one polynomial. 2u^3 <= 1 + 2u with u = |y| gives u < 6/5, so N < 36/25, e_3 = lam N = 1 and lam = 1 / N > 25/36; " +
                        "e_1 = lam + 2x <= lam < 1 and e_1 > 25/36 - 12/5 > -2, so e_1 is -1 or 0. " +
                        "For e_1 = 0, e_2 = 1/lam - lam^2 lies in (0, 1); for e_1 = -1, e_2 = 1/lam - lam - lam^2 lies in (-1, 1), so e_2 = 0 and lam^3 + lam^2 = 1. " +
                        "The compiled proof uses the coarser ranges -2 <= e_1 <= 0 and -3 <= e_2 <= 1 and excludes every other triple directly.")),
                    Paragraph(Text(
                        "The roots of X^3 + X^2 - 1. Here 3/4 < lam < 19/25 (lam is about 0.754878), x = -(1 + lam) / 2, N = lam^2 + lam = 1 / lam and (Im y)^2 = N - x^2, and the two inequalities become inequalities in lam alone that hold on (3/4, 19/25). " +
                        "Floating-point readings: y is about -0.877439 + 0.744862 i; the two sides of the first inequality are about 0.554819 and 0.592519, those of the second about 1.547381 and 2.947279.")),
                    Paragraph(Text(
                        "Necessity of the hypotheses. " +
                        "Integrality cannot be dropped: for lam = 1/2 the start 4 goes to 1 in one step; for lam = (1 + sqrt 5) / 4, a root of 4x^2 - 2x - 1 whose other root is about -0.309, the start 6 goes to 1 + sqrt 5 and then to 1. " +
                        "Neither 4 nor 6 is on the trivial list, both multipliers have degree at most 2 and all real conjugates below 1, and neither is an algebraic integer. " +
                        "The hypothesis on the real conjugates cannot be dropped, and < 1 cannot be relaxed to <= 1: lam = 2 - sqrt 2, a root of X^2 - 4X + 2 with the conjugate 2 + sqrt 2, sends 28/13 to 2 in five steps (28/13, (2/13)(2 - sqrt 2), 12 + (13/2) sqrt 2, 7 + 3 sqrt 2, 4 + sqrt 2, 2); " +
                        "for lam = 1 the start 4 goes to 2; for lam = 1 + sqrt 2 the start 3 goes to 1 + sqrt 2 and then to 1. None of 28/13, 4 and 3 is on the trivial list. " +
                        "The orbit of 28/13 is compiled in the frozen MirrorLargeConjugate; the registration of this theorem uses the orbit and degree lemmas compiled in the registration helper file of MirrorLargeConjugate and compiles the integrality of 2 - sqrt 2 over Z; the other orbits are hand computations, rechecked for this text. " +
                        "Whether the bound on the degree can be dropped is not known; without it the statement becomes the same question for algebraic integers of every degree.")),
                    Paragraph(Text(
                        "The conclusion cannot be turned into an equivalence with the existence of a real conjugate at least 1: such a conjugate does not by itself give a start off the trivial list, and this module makes no claim about multipliers with such a conjugate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-cubic-integers-left"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_left"),
                H("Left half-plane, radius form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let sigma be an embedding of Q(lam) into C with y = sigma(lam), Re y <= 0 and 1 + 2|y| < 2|y|^3. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list.")),
                    Paragraph(Text(
                        "What it is. This is a special case of the frozen classification on the closed left half-plane, mirrorStep_hits_iff_of_re_nonpos of MirrorOneDiscExact: the hypotheses imply its two inequalities. " +
                        "It is stated because the main theorem consumes it in case (K), where the norm of the non-real conjugate is the quantity that the coefficients control. " +
                        "On the imaginary axis it says the same as the frozen theorem: at Re y = 0 the right side of the second inequality minus its left side is 2u^6 - 2u^4 - u^3 = u^3 (2u^3 - 2u - 1) with u = |y|, and the first inequality reads u^2 < u^4, that is u > 1, which 1 + 2u < 2u^3 implies. " +
                        "The condition 1 + 2u < 2u^3 is u > u_0, where u_0, about 1.1915, is the real root of 2u^3 = 2u + 1.")),
                    Paragraph(Text(
                        "Proof. Write u = |y|, x = Re y, N = u^2. First, u > 7/6: at u = 7/6, 2u^3 = 343/108 < 10/3 = 1 + 2u, and 2u^3 - 2u - 1 increases for u >= 1. Also -u <= x <= 0. " +
                        "The first inequality is 0 < N (N - 1) + x (N + x). For N <= 4, x (N + x) >= -N^2 / 4, so the sum is at least N (3N/4 - 1) > 0 since N > 49/36 > 4/3; for N > 4, the minimum of x (N + x) on [-u, 0] is taken at x = -u, so the sum is at least N (N - 1) - u (N - u) = N (N - u) > 0. " +
                        "For the second inequality pass to tau = 1 / y: with rho = 1 / u and a = x / N in [-rho, 0] it reads rho^3 + (2 + 3a) rho^2 < (1 + a)(2 + 4a^2), multiplied by u^6. " +
                        "The hypothesis is rho^3 + 2 rho^2 < 2, which gives rho < 21/25. With n = rho^2 and t = -a in [0, rho] the difference of the two sides is (2 - 2n - rho n) - t (2 - 4t + 4t^2 - 3n), where the first bracket is positive; " +
                        "if 3n >= 2 the second bracket is at most 0, and if 3n < 2 then rho < 5/6 and a polynomial estimate in t and n closes the gap. " +
                        "Then mirrorStep_hits_iff_of_re_nonpos gives the conclusion.")),
                    Paragraph(Text(
                        "Hypotheses. Re y <= 0 cannot be dropped: for lam = 2 - sqrt 2 and the embedding of Q(lam) into C that sends lam to y = 2 + sqrt 2, |y| >= 3 gives 1 + 2|y| < 2|y|^3 and Re y > 0, while the start 28/13, which is not on the trivial list, reaches 2 in five steps; this example is compiled in the registration of this theorem. " +
                        "It is not known whether the hypothesis can be relaxed to Re y <= 0 or y not real. " +
                        "The condition 1 + 2|y| < 2|y|^3 is sharp on the imaginary axis, where it is equivalent to the hypotheses of the frozen theorem (hand derivation above); off the axis it is stronger than they are, as the roots of X^3 + X^2 - 1 show."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-cubic-integers-emb"),
                DeclarationHandle.Create(Module + "exists_emb"),
                H("Roots and embeddings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be a real number integral over Z and F a field with a Q-algebra structure. Every root y in F of the minimal polynomial of lam over Z is the image of lam under a ring homomorphism from Q(lam) to F.")),
                    Paragraph(Text(
                        "Proof. Since Z is integrally closed, the minimal polynomial of lam over Q is the image of the one over Z (minpoly.isIntegrallyClosed_eq_field_fractions' of Mathlib), so y is a root of the minimal polynomial over Q, " +
                        "and the bijection between Q-algebra homomorphisms from Q(lam) to F and such roots (IntermediateField.algHomAdjoinIntegralEquiv of Mathlib) gives the embedding, which sends the generator to y. " +
                        "This is an assembly of two Mathlib results; it carries no new mathematics. It is stated because the main theorem uses it in every case, to turn the real and the complex roots of the minimal polynomial into conjugates of lam. " +
                        "The proof does not use that lam is real and goes through for lam in any field that is a Q-algebra; the statement is kept for real lam because the mirror step is defined for real multipliers and all uses have that form.")),
                    Paragraph(Text(
                        "Hypotheses. Integrality over Z cannot be dropped: for lam = 1/2 the minimal polynomial over Z is 0, since no monic integer polynomial vanishes at 1/2, so every y is a root, while an embedding sends the non-zero generator to a non-zero value, so y = 0 is not reached; this example is compiled in the registration of this lemma. " +
                        "The root condition cannot be dropped: for lam = 0 every embedding sends lam to 0, so y = 1 is not reached (hand derivation)."))),
                DescribeRole.Lemma),
            Paragraph(Text(
                "Classification of the statements: the main theorem carries the case analysis on the coefficients, with the exclusion of case (A), the reduction of case (B) to X^3 + X^2 - 1 and the two inequalities for its roots; " +
                "the radius form carries the two polynomial inequalities that place a conjugate with Re y <= 0 and 1 + 2|y| < 2|y|^3 under the frozen left half-plane classification; the lemma on roots and embeddings is a direct assembly of two Mathlib results and is consumed by the main theorem.")))));
}
