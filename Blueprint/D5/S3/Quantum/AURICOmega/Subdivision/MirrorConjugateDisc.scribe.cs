using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorConjugateDiscDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorConjugateDisc.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a real multiplier lam and a field embedding of Q(lam), a set containing 1 and 2 and mapped into itself by s -> s / sigma(lam) + 2 and by s -> 2 / (s + 1) blocks every start outside it from reaching 1 or 2 on the mirror line; a two-disc condition on tau = 1 / sigma(lam) produces such a set and excludes all large rational starts, and a one-disc condition with sigma(lam) in the closed left half-plane gives the complete classification of the rational starts that reach 1 or 2.",
        H("Excluding finite mirror-line addresses through a complex conjugate"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam of the mirror-line module sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "A start t has a finite address when its orbit reaches 1 or 2. " +
                "The frozen theorem mirrorStep_hits_iff classifies the rational starts with a finite address when lam <= 0 or when lam has a real conjugate below -1: they are q = 1 and the solutions of 4 (-2)^k (q - 1) = q + 2. " +
                "This module replaces the real conjugate by an arbitrary field embedding, in particular a complex one.")),
            Paragraph(Text(
                "Mechanism. Every step is a field expression in lam and t, so an orbit started in Q(lam) stays in Q(lam), and a ring homomorphism sigma : Q(lam) -> L carries it to a sequence in L. " +
                "Read backwards, a corner step y = lam (x - 2) gives sigma(x) = tau sigma(y) + 2 with tau = 1 / sigma(lam), and a central step y = 2 / x - 1 gives sigma(x) = 2 / (sigma(y) + 1). " +
                "With the division of Lean, where 2 / 0 = 0, the identity 2 / ((2 / a - 1) + 1) = a holds for every a, including a = 0, so the central step can always be inverted. " +
                "Hence, if a set U in L contains 1 and 2 and is mapped into itself by h(s) = tau s + 2 and by c(s) = 2 / (s + 1), every start whose orbit reaches 1 or 2 has its image in U, and a start whose image lies outside U has no finite address. " +
                "The written form of this argument also asks that -1 lie outside U and that the orbit points be positive; neither is needed here. " +
                "No hypothesis on lam is needed: for lam = 0 a corner step lands on 0, and from a non-positive point the reading never becomes positive, which is iterate_nonpos of the mirror-line module.")),
            Paragraph(Text(
                "Two-disc condition. For tau complex, d < 1 and r > 0, put R1 = 1 / (1 - d) and consider, for every k, the disc around h^k(R1) of radius |tau|^k R1 and the disc around h^k(0) of radius |tau|^k r. " +
                "The map h sends the k-th disc of each kind onto the (k + 1)-st. TwoDisc tau d r asks of every disc one of two alternatives. " +
                "In the first, the real parts of the disc exceed -d; then c maps it into the disc around R1 of radius R1, because Re w > b > 0 implies |2 / w - 1 / b| < 1 / b, applied with w = s + 1 and b = 1 - d. " +
                "In the second, the disc stays at distance at least 2 / r from -1; then c maps it into the disc around 0 of radius r. " +
                "The disc around R1 of radius R1 contains 1 and 2, and both alternatives exclude -1 from the disc; so the union of all discs contains 1 and 2, avoids -1, and is invariant under h and c. " +
                "For |tau| <= 1 and tau != 1 the fixed point p = 2 / (1 - tau) of h satisfies h^k(c0) - p = tau^k (c0 - p), so the union is bounded, and rationals beyond the bound have no finite address.")),
            Paragraph(Text(
                "One-disc condition. OneDisc tau asks |tau|^k < Re h^k(1) for every k >= 1. " +
                "Then the closed discs around h^k(1) of radius |tau|^k form a set U1 that is invariant under h and c and lies in the open right half-plane together with the point 0: " +
                "the closed disc around 1 of radius 1 has non-negative real parts, with real part 0 only at 0, and Re s >= 0 gives |2 / (s + 1) - 1| = |1 - s| / |1 + s| <= 1. " +
                "If moreover sigma(lam) lies in the closed left half-plane and lam != 0, no point sigma(lam) x with x > 0 rational lies in U1. " +
                "A rational orbit can then only reach 1 or 2 along central steps, because its first corner step lands on lam (q - 2) with q - 2 > 0 rational, whose image is outside U1. " +
                "Along central steps the orbit is the orbit of mirrorStep 0, which the frozen classification describes at multiplier 0.")),
            Paragraph(Text(
                "Literature. Blocking finite expansions through a conjugate is the classical device for beta-expansions: Schmidt, On periodic expansions of Pisot numbers and Salem numbers, Bull. London Math. Soc. 12 (1980), 269-278, and Frougny and Solomyak, Finite beta-expansions, Ergodic Theory Dynam. Systems 12 (1992), 713-723, where a conjugate of modulus greater than one, or a real conjugate of the wrong sign, prevents finiteness. " +
                "No source stating the two-disc condition, the one-disc condition or the invariant-set mechanism for this mirror-line reading was found; not finding a source does not show that none exists. The statements below are derived in this repository.")),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-chain"),
                DeclarationHandle.Create(Module + "mem_of_reflTransGen"),
                H("The mechanism along a chain of steps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let K and L be fields with 2 != 0 in L, sigma : K -> L a ring homomorphism, lam in K non-zero, and U a subset of L mapped into itself by s -> sigma(lam)^(-1) s + 2 and by s -> 2 / (s + 1). " +
                        "If t0 reaches t by a finite chain of steps y = lam (x - 2) and y = 2 / x - 1, in any order and without any side condition, and sigma(t) is in U, then sigma(t0) is in U. " +
                        "The proof inverts the chain step by step from its end.")),
                    Paragraph(Text(
                        "Both hypotheses are needed. lam != 0: for K = L = Q, lam = 0 and U the non-negative rationals, U is closed under s -> 0 s + 2 and under c, and the chain -5 -> 0 ends in U while -5 is not in U. " +
                        "2 != 0: over the rational functions in one variable over F_2, with lam = 1 and U = {0, 1}, the central step sends X to 2 / X - 1 = 1, U is closed under both maps, and X is not in U. " +
                        "Both examples are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-mechanism"),
                DeclarationHandle.Create(Module + "mirrorStep_iterate_ne_of_not_mem"),
                H("The mechanism on the mirror line"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real, sigma : Q(lam) -> L a ring homomorphism into a field, and U a subset of L containing 1 and 2 and mapped into itself by s -> sigma(lam)^(-1) s + 2 and by s -> 2 / (s + 1). " +
                        "Then every t0 in Q(lam) with sigma(t0) outside U satisfies, for every n, (mirrorStep lam)^n(t0) != 1 and != 2. " +
                        "The start is any element of Q(lam), not only a rational; the rational case is the instance t0 = q, with sigma(q) = q, and is used inside the two-disc criterion below. " +
                        "The field L has characteristic zero automatically, because sigma is injective; no characteristic hypothesis is stated, and 2 != 0 in L is derived from sigma. " +
                        "There is no hypothesis on lam, no condition that -1 lies outside U, and no sign condition on the start.")),
                    Paragraph(Text(
                        "The proof is induction on the number of steps for an arbitrary start: each real step is rewritten as the image of the same field expression in Q(lam), corner steps are inverted by h when lam != 0, and when lam = 0 a corner step reaches 0, after which the orbit stays non-positive and cannot reach 1 or 2.")),
                    Paragraph(Text(
                        "The hypotheses 1 in U and 2 in U are needed. For lam = 0, tau = 1 / 0 = 0 in Lean, and U the orbit of 2 under c, U contains 2, is closed under s -> 0 s + 2 and under c, and does not contain 1, while the start 1 reads 1 at n = 0. " +
                        "For lam = -1, so that tau = -1, the set U = {1} is closed under both maps and does not contain 2, while the start 2 reads 2 at n = 0. " +
                        "Both examples are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-two-disc-condition"),
                DeclarationHandle.Create(Module + "TwoDisc"),
                H("The two-disc condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "TwoDisc tau d r holds when for every k, with R1 = 1 / (1 - d) and h(s) = tau s + 2: " +
                    "Re h^k(R1) - |tau|^k R1 >= -d or |h^k(R1) + 1| - |tau|^k R1 >= 2 / r, and Re h^k(0) - |tau|^k r >= -d or |h^k(0) + 1| - |tau|^k r >= 2 / r. " +
                    "The first alternative says that the k-th disc of the corresponding kind has real parts above -d, the second that it stays at distance at least 2 / r from -1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-two-disc-set"),
                DeclarationHandle.Create(Module + "twoDiscSet"),
                H("The union of the discs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "twoDiscSet tau d r is the union over k of the open disc around h^k(R1) of radius |tau|^k R1 and the open disc around h^k(0) of radius |tau|^k r. " +
                    "It is named because three statements below refer to it."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-invariance"),
                DeclarationHandle.Create(Module + "twoDiscSet_invariant"),
                H("Invariance of the two-disc set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let tau be complex, d < 1, r > 0 and TwoDisc tau d r. Then twoDiscSet tau d r contains 1 and 2, does not contain -1, and is mapped into itself by s -> tau s + 2 and by s -> 2 / (s + 1). " +
                        "Nothing is assumed of tau; for tau = 0 the image of h is the point 2. " +
                        "The written form also assumes d > 0, which is used only for 2 to lie in the disc around R1 of radius R1. " +
                        "It follows from the other hypotheses: the condition at the disc around 0 of index 0 reads -r >= -d or 1 - r >= 2 / r, and the second alternative is impossible for r > 0 since r - r^2 <= 1/4; so r <= d and d > 0.")),
                    Paragraph(Text(
                        "The two remaining hypotheses are needed. d < 1: for tau = 0, d = 2 and r = 1/2, TwoDisc holds, R1 = -1, and the union is the disc around 0 of radius 1/2, which does not contain 1. " +
                        "r > 0: for tau = -1, d = 1/2 and r = -1/100, the centres h^k(2) and h^k(0) alternate between 2 and 0, TwoDisc holds because the second alternative is weak when 2 / r = -200, and -1 lies in the disc around h(2) = 0 of radius 2. " +
                        "Both examples are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-fixed-point"),
                DeclarationHandle.Create(Module + "iter_sub_fix"),
                H("Iterates measured from the fixed point"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let tau be complex with tau != 1, c0 complex and k a natural number. With p = 2 / (1 - tau), the fixed point of h s = tau s + 2, the k-th iterate satisfies h^k(c0) - p = tau^k (c0 - p). " +
                    "The hypothesis is needed: for tau = 1 the iterates are c0 + 2k, while in Lean 2 / (1 - 1) = 2 / 0 = 0, so the identity would read c0 + 2k = c0. " +
                    "The size estimate below and the one-disc region module use this identity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-size"),
                DeclarationHandle.Create(Module + "norm_lt_of_mem_twoDiscSet"),
                H("Size of the two-disc set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let tau be complex with |tau| <= 1 and tau != 1, and d, r real. Every point s of twoDiscSet tau d r satisfies |s| < 4 / |1 - tau| + max(2 R1, r). " +
                        "TwoDisc is not used, and neither is d < 1: when R1 <= 0 the discs of the first kind are empty. " +
                        "The proof writes h^k(c0) - p = tau^k (c0 - p) for p = 2 / (1 - tau), so a point of the k-th disc is within |c0 - p| + R of p.")),
                    Paragraph(Text(
                        "Both hypotheses are needed. |tau| <= 1: for tau = 2 and d = 1/2, so that R1 = 2, the discs of the first kind are centred at 2^(k+2) - 2 with radius 2^(k+1), so the union contains all large positive reals; for other d the centres are 2^k (R1 + 2) - 2 and the radii 2^k R1. " +
                        "tau != 1: for tau = 1 the discs are translated along the real axis by 2 at every step, so the union is unbounded, while in Lean 4 / |1 - 1| = 4 / 0 = 0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-criterion"),
                DeclarationHandle.Create(Module + "mirrorStep_iterate_ne_of_twoDisc"),
                H("The two-disc criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real, sigma : Q(lam) -> C a ring homomorphism and tau = sigma(lam)^(-1), with d < 1, r > 0, TwoDisc tau d r, |tau| <= 1 and tau != 1. " +
                        "Then every rational q >= 4 / |1 - tau| + max(2 R1, r) satisfies (mirrorStep lam)^n(q) != 1 and != 2 for every n. " +
                        "This is a composition of the three statements above: the invariance gives the set, the size bound puts q outside it, and the mechanism at the start q concludes.")),
                    Paragraph(Text(
                        "Each hypothesis is needed. |tau| <= 1: for lam = 1/2, so that tau = 2, TwoDisc 2 (1/2) (1/2) holds, the bound is 4 / 1 + 4 = 8, and q = 10 reaches 1 in two steps, 10 -> 4 -> 1. " +
                        "tau != 1: for lam = 1, so that tau = 1, TwoDisc 1 (1/2) (1/2) holds, |tau| = 1, the bound is 4 / 0 + 4 = 4 in Lean, and q = 4 reaches 2 in one step. " +
                        "d < 1 and r > 0 enter through the invariance, where they are needed. " +
                        "The two examples are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-near-one"),
                DeclarationHandle.Create(Module + "twoDisc_of_near_one"),
                H("A sufficient condition for a multiplier close to 1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let rho > 0 and phi be real and K = floor(pi / (3 phi)). If (K + 1) rho^K >= 7 and |2 / (1 - rho e^(-i phi))| (1 - rho^(pi / (2 phi))) >= 9, then TwoDisc (rho e^(-i phi)) (1/2) (1/2). " +
                        "The proof writes h^k(c0) = 2 sum_{j<k} tau^j + c0 tau^k and Re tau^j = rho^j cos(j phi). " +
                        "For k <= K every cosine is at least 1/2 and the first alternative holds for both discs. " +
                        "For K < k and k phi <= pi / 2 the real part of 1 + 2 sum_{j<k} tau^j is at least 1 + (K + 1) rho^K >= 8, and for k phi > pi / 2 one has rho^k <= rho^(pi / (2 phi)) and |1 + p (1 - tau^k)| >= |p| (1 - rho^k) - 1 >= 8 with p = 2 / (1 - tau); in both cases the second alternative holds.")),
                    Paragraph(Text(
                        "The written form also assumes phi <= pi / 3; it is not used and is not stated. " +
                        "The proof uses phi > 0 and rho < 1, which are not assumed because the numerical conditions imply them. If phi <= 0 then pi / (3 phi) <= 0, so K = 0 and the first condition reads 1 >= 7. If phi > 0 and rho >= 1 then rho^(pi / (2 phi)) >= 1, so the left side of the second condition is at most 0. " +
                        "The hypothesis rho > 0 is used by the proof and is kept; no derivation of it from the two conditions was found. " +
                        "The hypotheses are satisfiable: rho = 19/20 and phi = pi/60 satisfy both conditions, which is compile-checked outside the module. This rho e^(-i phi) is not shown to be the inverse of a conjugate of any real lam, so the criterion below has no compiled instance with a genuine conjugate. " +
                        "The conclusion is not unconditional: for rho = 0.97 and phi = 1, where both numerical hypotheses fail, TwoDisc (rho e^(-i phi)) (1/2) (1/2) fails at k = 3, where both alternatives fail for the disc of the first kind; this was checked numerically in floating point and in ball arithmetic and is not compile-checked. " +
                        "No example showing that each numerical hypothesis is needed on its own is known."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-near-one-criterion"),
                DeclarationHandle.Create(Module + "mirrorStep_iterate_ne_of_near_one"),
                H("The criterion for a conjugate close to 1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let lam be real and sigma : Q(lam) -> C a ring homomorphism with sigma(lam)^(-1) = rho e^(-i phi) or sigma(lam)^(-1) = rho e^(i phi), where rho and phi satisfy the hypotheses of the previous theorem. " +
                    "Then every rational q >= 4 / |1 - rho e^(-i phi)| + 4 satisfies (mirrorStep lam)^n(q) != 1 and != 2 for every n. " +
                    "Both signs are covered by one theorem with a disjunctive hypothesis; the second sign is reduced to the first by composing sigma with complex conjugation, which does not change |1 - tau|. " +
                    "This is a composition of the two-disc criterion with the previous theorem, at d = r = 1/2, where max(2 R1, r) = 4."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-classification-reduction"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_forall_iff"),
                H("Reduction of the complete classification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real, with no further hypothesis. " +
                        "Every rational q satisfies: q reaches 1 or 2 under mirrorStep lam if and only if q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural number k, " +
                        "exactly when for every rational x > 0 and every n the point (mirrorStep lam)^n(lam x) is neither 1 nor 2.")),
                    Paragraph(Text(
                        "Proof. From right to left: if the orbit of q reaches 1 or 2, induction on the number of steps shows that it never passes a point above 2, since central steps keep the orbit rational and the first corner step from a rational r > 2 lands on lam (r - 2), which by hypothesis never reaches 1 or 2. " +
                        "So the orbit is an orbit of mirrorStep 0, and the frozen mirrorStep_hits_iff at multiplier 0 gives the right-hand side. " +
                        "Conversely, the frozen classification at multiplier 0 gives a hit of mirrorStep 0; before that hit the orbit never exceeds 2, since above 2 the next point is 0 and the orbit then stays non-positive, so it is also an orbit of mirrorStep lam. " +
                        "From left to right: for rational x > 0 the start x + 2 > 2 is not in the list, because the list members are exactly the rationals that reach 1 or 2 under mirrorStep 0, while x + 2 goes to 0 in one step and stays non-positive; its next point under mirrorStep lam is lam x, so lam x never reaches 1 or 2.")),
                    Paragraph(Text(
                        "Literature: elementary reduction, no source claimed. " +
                        "The statement makes no assumption on lam, so the abstract classification below and any other exclusion argument for the points lam x share this reduction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-classification-ray"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_ray"),
                H("Complete classification, abstract form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real, sigma : Q(lam) -> L a ring homomorphism into a field, and U a subset of L containing 1 and 2, mapped into itself by s -> sigma(lam)^(-1) s + 2 and by s -> 2 / (s + 1), and avoiding the ray of points sigma(lam) x with x > 0 rational. " +
                        "Then a rational q reaches 1 or 2 under mirrorStep lam if and only if q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural number k. " +
                        "The right-hand side is literally the right-hand side of the frozen mirrorStep_hits_iff.")),
                    Paragraph(Text(
                        "Proof. This is a composition of the reduction above, from right to left, with the mechanism on the mirror line: for rational x > 0 the point lam x is the image in R of the element lam x of Q(lam), whose sigma-image sigma(lam) x lies outside U by the ray condition, so its orbit never reaches 1 or 2. " +
                        "No case distinction on lam is needed.")),
                    Paragraph(Text(
                        "The ray condition is needed: for lam = 1/2, L = R, sigma the inclusion and U the positive reals, U contains 1 and 2 and is closed under s -> 2 s + 2 and s -> 2 / (s + 1), q = 10 reaches 1 by 10 -> 4 -> 1, and 10 does not satisfy the right-hand side, since 36 (-2)^k = 12 would give 3 (-2)^k = 1. " +
                        "This example is compile-checked; the check is not part of the module. " +
                        "Any invariant set may be used for U, the two-disc set included; for the two-disc set the ray condition has to be checked separately, and no criterion for it is stated here."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-one-disc-condition"),
                DeclarationHandle.Create(Module + "OneDisc"),
                H("The one-disc condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "OneDisc tau holds when |tau|^k < Re h^k(1) for every k >= 1, with h(s) = tau s + 2: every closed disc around h^k(1) of radius |tau|^k with k >= 1 lies in the open right half-plane."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-one-disc-invariance"),
                DeclarationHandle.Create(Module + "oneDisc_invariant"),
                H("Invariance of the one-disc set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let tau be complex with OneDisc tau and let U be the union over k of the closed discs around h^k(1) of radius |tau|^k. " +
                        "Then U contains 1 and 2, is mapped into itself by s -> tau s + 2 and by s -> 2 / (s + 1), and every point of U has positive real part or is 0. Nothing else is assumed of tau. " +
                        "The set is passed as a hypothesis U = (the union), so that the five conclusions can name it.")),
                    Paragraph(Text(
                        "OneDisc is needed for the last conclusion: for tau = -2 the disc of index 1 is the closed disc around 0 of radius 2, which contains -1. " +
                        "The conclusion cannot be strengthened to positive real part: 0 lies in the closed disc around 1 of radius 1. " +
                        "Both examples are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-classification"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_oneDisc"),
                H("Complete classification for a conjugate in the closed left half-plane"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real and sigma : Q(lam) -> C a ring homomorphism with Re sigma(lam) <= 0 and OneDisc (sigma(lam)^(-1)). " +
                        "Then a rational q reaches 1 or 2 under mirrorStep lam if and only if q = 1 or 4 (-2)^k (q - 1) = q + 2 for some natural number k. There is no other hypothesis on lam. " +
                        "For lam <= 0 this is the frozen mirrorStep_hits_iff. For lam > 0, sigma(lam) is non-zero, a point sigma(lam) x with x > 0 is non-zero with non-positive real part, so it lies outside the one-disc set, and the abstract classification applies. " +
                        "So this theorem is the abstract classification together with the invariance of the one-disc set.")),
                    Paragraph(Text(
                        "Relation to the frozen classification. mirrorStep_hits_iff assumes lam <= 0 or a real conjugate below -1. " +
                        "The second branch is the case of a negative real sigma(lam) < -1; then sigma(lam)^(-1) = -a with 0 < a < 1, OneDisc(-a) holds by the next theorem, and Re sigma(lam) < 0, so both hypotheses here hold. " +
                        "This theorem widens that branch from the negative real axis to complex conjugates in the closed left half-plane that satisfy OneDisc. " +
                        "Its proof calls the frozen theorem at multiplier 0 and for lam <= 0, so it extends the frozen classification and does not replace it.")),
                    Paragraph(Text(
                        "Re sigma(lam) <= 0 is needed: for lam = 1/2 and sigma the inclusion into C, tau = 2, h^k(1) = 3 2^k - 2 > 2^k, so OneDisc 2 holds, while q = 10 reaches 1 and does not satisfy the right-hand side; this example is compile-checked, the check is not part of the module. " +
                        "OneDisc is needed: for lam = 1 / sqrt 3 and sigma sending lam to -1 / sqrt 3, Re sigma(lam) < 0 and tau = -sqrt 3, and at k = 1 one has |tau| = sqrt 3 > 2 - sqrt 3, so OneDisc fails; q = 28/5 reaches 1 in eleven steps, in the order corner, corner, central, five corners, central, two corners, and does not satisfy the right-hand side. " +
                        "This second example was computed in exact arithmetic in Q(sqrt 3) and is not compile-checked.")),
                    Paragraph(Text(
                        "Worked example, a hand check that is not compiled: the positive root lam of x^3 + x^2 + 4x - 1, about 0.2332. " +
                        "Its other two roots are complex conjugates with real part -(1 + lam) / 2 < 0 and squared modulus 1 / lam > 4, so Re sigma(lam) <= 0 and |tau| = sqrt(lam), about 0.483, is below 1/2 for the corresponding embeddings; by the explicit sufficient condition below OneDisc tau holds, and the classification applies to this lam. " +
                        "This is the only example given with a non-real conjugate, and neither this theorem nor the face form below has a compiled instance with a non-real conjugate. Real conjugates below -1 satisfy both hypotheses by the next theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-real"),
                DeclarationHandle.Create(Module + "oneDisc_neg_real_iff"),
                H("The one-disc condition on the real axis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real a, OneDisc(-a) holds if and only if a < 1. The iterates h^k(1) = c_k are real with c_(k+1) = 2 - a c_k. " +
                    "For 0 <= a < 1, induction for k >= 1 gives a^k < c_k and c_k + a^k <= 2. For a < 0, induction gives (-a)^k <= c_k for every k, so c_(k+1) = 2 + (-a) c_k > (-a)^(k+1). " +
                    "Conversely, the condition at k = 1 reads |a| < 2 - a, which forces a < 1. " +
                    "Composing a real embedding sigma : Q(lam) -> R with the inclusion R -> C, a real conjugate sigma(lam) < -1 gives tau = -a with 0 < a < 1, so this covers the conjugate branch of the frozen classification."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-face"),
                DeclarationHandle.Create(Module + "face_hits_iff_of_oneDisc"),
                H("The face form of the classification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam > 0 and sigma : Q(lam) -> C with OneDisc (sigma(lam)^(-1)) and Re sigma(lam) <= 0. For reals a, b > 0 with rational ratio and P one of (a, b, b), (b, a, b), (b, b, a), " +
                        "the face reading faceStep (1 / lam) started at P reaches a vertex or the centre if and only if a = b or 4 (-2)^k (a - b) = a + 2 b for some natural number k. " +
                        "This has the same shape as the frozen face_hits_iff, with the hypothesis of a real conjugate below -1 replaced by the two hypotheses of the classification above. " +
                        "It is face_hits_iff_of_mirror_hits_iff of the mirror-line module, which reduces the face reading to mirrorStep lam at a / b = q and rewrites the q-form into the a, b-form, applied with the classification above at q.")),
                    Paragraph(Text(
                        "lam > 0 cannot be dropped. Take lam = -3 and sigma the inclusion of Q(-3) = Q in C, so that tau = -1/3, OneDisc tau holds by the previous theorem and Re sigma(lam) = -3 <= 0. " +
                        "For a = 2, b = 1 and P = (2, 1, 1) the right-hand side holds with k = 0, since 4 (2 - 1) = 2 + 2. " +
                        "But the orbit is (1/2 + (3/2) c_n, c_n, c_n) with c_n = (-1/3)^n, beginning (2, 1, 1) -> (0, -1/3, -1/3) -> (2/3, 1/9, 1/9); the corner step at the first coordinate applies at every step because c_n <= 1, and since c_n != 0 and c_n != -1 the orbit reaches neither a vertex nor the centre. " +
                        "The closed form for all n, the failure to reach a vertex or the centre, and the hypotheses on sigma are compile-checked; the check is not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-conjugate-disc-half"),
                DeclarationHandle.Create(Module + "oneDisc_of_norm_le_half"),
                H("An explicit sufficient condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Every complex tau with |tau| <= 1/2 satisfies OneDisc tau. " +
                        "For k >= 1, induction gives |h^k(1) - 2| + |tau|^k < 2: at k = 1 the left side is 2 |tau| <= 1, and h^(k+1)(1) - 2 = tau h^k(1) bounds the next left side by |tau| (2 + |h^k(1) - 2| + |tau|^k), which is less than 4 |tau| <= 2 when tau != 0 and is 0 otherwise. " +
                        "Then Re h^k(1) >= 2 - |h^k(1) - 2| > |tau|^k.")),
                    Paragraph(Text(
                        "The constant 1/2 is what the triangle inequality gives and is not optimal: a computer certificate in the book repository gives 0.839144; that certificate is not part of this module."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Not stated in this module: the computer certificate that |mu| >= 1.19169 implies the one-disc condition for mu = sigma(lam); the location of the roots of the family x^n + 2 x^2 + x - 1, to which the criterion for a conjugate close to 1 applies; " +
                "a tail lemma reducing TwoDisc to finitely many k; and a criterion for the ray condition of the abstract classification when U is the two-disc set. " +
                "Classification of the statements: the two-disc criterion is a composition of the mechanism on the mirror line, the invariance and the size bound; the criterion for a conjugate close to 1 is the two-disc criterion with the sufficient condition near 1; " +
                "the abstract classification is the reduction of the complete classification with the mechanism on the mirror line; the classification for a conjugate in the closed left half-plane is the abstract classification with the invariance of the one-disc set; the face form is that classification with face_hits_iff_of_mirror_hits_iff of the mirror-line module.")))));
}
