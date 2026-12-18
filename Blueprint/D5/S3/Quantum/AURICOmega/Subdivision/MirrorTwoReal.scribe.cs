using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorTwoRealDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorTwoReal.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If two real embeddings of Q(lam) send lam to different values y1, y2 with y1 > 1 and 3 (y1 - 1)(y2 - 1) >= 2, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; the proof applies the frozen ray criterion to the set of field elements whose two images a, b satisfy 0 < a, 0 < b <= 2 y2 / (y2 - 1), b / y2 < a / y1, y1 (1 + a) < y2 (1 + b) and a - b < 3 (y2 - y1) for y1 < y2; consequently the same holds for every algebraic integer lam of degree at least 2 all of whose complex conjugates are real and greater than 1, through the norm of g - 1 and its two largest factors.",
        H("Two real conjugates above one"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2) and t <= 2 to 2 / t - 1. " +
                "A rational start q is on the trivial list when q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural k; these starts reach 1 or 2 for every multiplier. " +
                "Write g for the generator lam of Q(lam) and, for an embedding sigma of Q(lam), y = sigma(g), a conjugate of lam. " +
                "The frozen ray criterion mirrorStep_hits_iff_of_ray of MirrorConjugateDisc gives the trivial list as soon as some embedding sigma and some set U containing 1 and 2, mapped into itself by s -> sigma(g)^(-1) s + 2 and by s -> 2 / (s + 1), miss the ray sigma(g) x, x a positive rational.")),
            Paragraph(Text(
                "The question. Every frozen criterion on the mirror line uses a set U cut out by one conjugate. " +
                "A real conjugate above 1 is a blind spot for every such criterion: lam itself may be that conjugate, and for lam > 1 there are starts off the trivial list that reach 1 or 2 (lam = 2 + sqrt 2, whose conjugate 2 - sqrt 2 sends 28/13 to 2 in five steps), so no criterion that looks at one positive real conjugate alone can hold. " +
                "Multipliers all of whose conjugates are real and greater than 1, such as the two roots of X^2 - 5X + 5, were therefore not covered. " +
                "This module gives the first criterion that uses two conjugates jointly: one address q = 2 + x runs along one orbit in each of two real worlds y1 != y2, both above 1, and the same backward word w leading to 1 or 2 would give w_{y1}(s0) / y1 = x = w_{y2}(s0) / y2. " +
                "The proof shows that under 3 (y1 - 1)(y2 - 1) >= 2 the difference w_{y1}(s0) / y1 - w_{y2}(s0) / y2 keeps one sign for every word and never vanishes.")),
            Paragraph(Text(
                "Literature. For beta expansions, the classical argument that a second real conjugate greater than 1 cannot exist, from the work of K. Schmidt on periodic expansions and Pisot and Salem numbers, uses that all terms of the sum of d_i (beta^(-i) - gamma^(-i)) have one sign. " +
                "This module is a nonlinear version of the same idea in a system with a fractional linear branch, where one sign no longer holds automatically and the condition 3 (y1 - 1)(y2 - 1) >= 2 is needed. " +
                "The cited classical argument was not checked against the source; the similarity is stated from memory. " +
                "No source stating the results of this module was found; not finding a source does not show that none exists. No novelty is claimed.")),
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
                        "This is the only use of the hypothesis 3 (y1 - 1)(y2 - 1) >= 2, and it is used exactly once: it is the inequality 2 y2 / (y2 - 1) <= 3 y2 (y1 - 1).")),
                    Paragraph(Text(
                        "The step s -> 2 / (s + 1) maps (a, b) to (2/(1 + a), 2/(1 + b)). The box is kept since 2/(1 + b) < 2 < F. " +
                        "The new P1 is 2/(y2 (1 + b)) < 2/(y1 (1 + a)), which is the old P2. " +
                        "After cross-multiplication the new P2 has difference D (1 + a)(1 + b) + 2 (D + (a y2 - b y1)), positive by the old P1. " +
                        "The new P3 is 2 (b - a) < 3D (1 + a)(1 + b): the old P1 gives (b - a) y1 < a D, so 2 (b - a) < 2 a D < 3D (1 + a)(1 + b). " +
                        "The ray: sigma_i(g x) = y_i x, and P1 at (y1 x, y2 x) reads x < x. So no point of the ray lies in U, and the ray criterion gives the conclusion.")),
                    Paragraph(Text(
                        "Necessity of the hypotheses. " +
                        "The constant 2 cannot be lowered below about 1.98 (exact computation and hand derivation). The polynomial 72 X^12 - 191 X^11 + 48 (X^10 + X^9 + ... + X + 1) is irreducible over Q and has two real roots above 1, y1 about 1.691062 and y2 about 1.955497, with 3 (y1 - 1)(y2 - 1) about 1.98092; " +
                        "the start 526/239 is not on the trivial list and reaches 2 in exactly 14 steps under both multipliers. " +
                        "The orbit was computed exactly in the quotient field Q[X]/(P), with the branch decisions taken from 60-digit floating-point values, the branches agreeing for both roots; it is not compiled. " +
                        "A hand derivation shows that this is the limit: the word made of k steps s -> 2 + s/z and then one step s -> 2/(1 + s) tends, as k grows, to g_inf(z) = 2 (z - 1) / (z (3z - 1)), and g_inf(y1) = g_inf(y2) with y1 != y2 holds exactly when 3 (y1 - 1)(y2 - 1) = 2. " +
                        "The exceptional pairs for finite k approach this curve from the side below 2; in the same family, with exact polynomials and irreducibility but numerical roots, the product 3 (y1 - 1)(y2 - 1) reads about 1.3139 for k = 5, 1.8537 for k = 8 and 1.9809 for k = 12. None of these multipliers is an algebraic integer.")),
                    Paragraph(Text(
                        "y1 > 1 cannot be dropped (exact computation, not compiled): lam = (1 + sqrt 11)/10, about 0.4317, a root of 10 X^2 - 2X - 1 with the other root (1 - sqrt 11)/10, about -0.2317, has both conjugates below 1 and 3 (y1 - 1)(y2 - 1) = 21/10 >= 2, while the start 12, which is not on the trivial list, goes to 1 + sqrt 11 and then to 1. " +
                        "y1 != y2 cannot be dropped: for lam = 2 and sigma_1 = sigma_2 the start 3 goes to 2 in one step and 3 is not on the trivial list; this example is compiled in the registration of this theorem. " +
                        "The hypothesis y2 > 1 is not stated because it follows from the others; the compiled proof derives it. " +
                        "Whether one real conjugate above 1 together with a non-real conjugate gives a criterion is a different statement that needs another invariant; this module does not address it."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-two-real-totally-real"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_totally_real"),
                H("Totally real algebraic integers above one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and integral over Z, with minimal polynomial over Q of degree at least 2, and suppose every embedding sigma of Q(lam) into C sends g to a real number greater than 1. " +
                        "Then for every rational q the orbit of q under mirrorStep lam reaches 1 or 2 if and only if q is on the trivial list. " +
                        "Examples: X^2 - 5X + 5 (roots about 1.382 and 3.618), X^2 - 6X + 6 (about 1.268 and 4.732), X^3 - 8X^2 + 19X - 13 (about 1.198, 2.555 and 4.247); in general both roots of X^2 - TX + n are greater than 1 exactly when 2 < T <= n and T^2 > 4n.")),
                    Paragraph(Text(
                        "Proof. Let K = Q(lam) and d = [K : Q] >= 2. The generator g is integral over Z, so g - 1 is, and its norm N_{K/Q}(g - 1) is an integer. " +
                        "It equals the product of sigma(g) - 1 over the d embeddings sigma of K into C (Algebra.norm_eq_prod_embeddings of Mathlib); by hypothesis each factor is a positive real p_sigma = Re sigma(g) - 1, so the product is a positive integer and at least 1. " +
                        "Distinct embeddings take distinct values at g. Take sigma_a with the largest p and sigma_b with the largest p among the others: 1 <= prod p <= p_a p_b^(d-1); if p_b >= 1 then p_a p_b >= p_b^2 >= 1, and if p_b < 1 then p_b^(d-1) <= p_b; in both cases p_a p_b >= 1, so 3 p_a p_b >= 2. " +
                        "The numbers Re sigma_a(g) and Re sigma_b(g) are real roots of the minimal polynomial of lam over Z; exists_emb of MirrorCubicIntegers turns them into real embeddings, and the two real conjugates theorem applies.")),
                    Paragraph(Text(
                        "Necessity of the hypotheses. " +
                        "The degree bound cannot be dropped: lam = 2 has degree 1 and its only conjugate 2 is greater than 1, while the start 3 goes to 2 in one step and is not on the trivial list; this example is compiled in the registration of this theorem. " +
                        "That all conjugates are real cannot be dropped (exact computation, not compiled): the real root lam, about 1.8393, of X^3 - X^2 - X - 1 has a pair of non-real conjugates of modulus about 0.737, and the start 4 reaches 2 in three steps (4, 2 lam, 2 lam^2 - 2 lam, 2) while it is not on the trivial list. " +
                        "Greater than 1 cannot be relaxed to real: lam = 2 - sqrt 2, with the conjugate 2 + sqrt 2, sends 28/13 to 2 in five steps; this orbit is compiled in the registrations of MirrorLargeConjugate. " +
                        "Whether integrality can be dropped is not known. The proof uses it only for the step prod (y_i - 1) >= 1, and the degree-twelve exception above is not totally real.")),
                    Paragraph(Text(
                        "This is not the strongest consequence of the two real conjugates theorem. Among totally real cubic algebraic integers with exactly one conjugate in (-1, 1) and the other two above 1, that theorem covers those with 3 (y2 - 1)(y3 - 1) >= 2. " +
                        "Among the irreducible cubics of this kind with coefficients of absolute value at most 9 there are 247; 225 satisfy the condition and 22 do not (computation, not compiled). " +
                        "The 22 all have |P(1)| = 1 and the third root in (-1, -1/2], for example X^3 - 5X^2 + 2X + 3. In floating-point experiments no start off the trivial list reached 1 or 2 for them, but there is no proof; these 22 cubics are open. " +
                        "This mixed case is not part of the statement, since it does not have a clean form."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the two real conjugates theorem carries the joint invariant P1 - P3 with the box and the three invariance steps, applied through the frozen ray criterion; " +
                "the totally real theorem carries the norm argument and the choice of the two largest factors, and consumes the two real conjugates theorem and the public lemma exists_emb of MirrorCubicIntegers.")))));
}
